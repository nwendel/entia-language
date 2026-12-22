import Entia.Core.StateGraph

/-!
# Owned lists, `if`, `for each` and `fail`: lowering (SPEC.md §11.2, Core v3, E5)

An aggregate that owns lists of entities is checked on capped counts
(SPEC.md §7.14.7): the abstract state gets, per owned list and per tag of
its entities, one count that is none, one or many. This file lowers such an
aggregate into an ordinary `AggregateDecl`: every count becomes one more
dimension with the three states 0 (none), 1 (one), 2 (many), and every
public action becomes the flat actions it can behave as. The proved checker
(`check`, Check.lean) then runs on the result unchanged, so `check_sound`,
`check_complete` and `counterexample_valid` hold for the lowered aggregate.

The Rust checker lowers the same way (`crates/entia_check/src/lower.rs`);
the order of the produced steps is part of the definition, because results
name steps by number (SPEC.md §11.1).

TRUSTED DEFINITIONS (Core v3, SPEC.md §11): `LExpr`, `Stmt`, `LAction`,
`LAggregate`, and the lowering `LAggregate.lower` with everything it uses.
That the lowered aggregate has a step for every run of a whole action on
real lists is proved in `Lowering.lean` (`lower_steps`).
-/

namespace Entia.Core

/-- Tag expressions as written (SPEC §7.7, §7.14.5): `TagExpr` plus the
quantifiers over an owned list and, inside `for each`, the loop's entity. -/
inductive LExpr where
  | is (dim : Nat) (states : List Nat)
  | not (e : LExpr)
  | and (a b : LExpr)
  | or (a b : LExpr)
  | lit (b : Bool)
  /-- `all list.dim is states` -/
  | all (list dim : Nat) (states : List Nat)
  /-- `any list.dim is states` -/
  | any (list dim : Nat) (states : List Nat)
  /-- every entity of `list` satisfies `p`, read on the entity's own states:
  an invariant written inside the entity (SPEC §7.14.8) -/
  | each (list : Nat) (p : TagExpr)
  /-- `x.dim is states`, `x` the loop's entity -/
  | line (dim : Nat) (states : List Nat)
  /-- `x.list |> all(..)` (`all` true) or `any(..)` on one of the loop
  entity's own owned lists (§7.14.10): the tags do not decide it. -/
  | sub (all : Bool) (list dim : Nat) (states : List Nat)
  /-- A condition on data of the loop's entity, inside `for each` over the
  aggregate's owned list `list` (§7.56): the tags do not decide it, and it
  may hold for some entities and not for others. In the run form `p` is the
  argument that holds its value for every entity of the list before the
  step, in list order (`Entia.Run.atomOf`); in Core a number of its own. -/
  | data (list p : Nat)
  /-- The part on data of a condition outside any `for each` (§7.7.1): the
  `Bool` the action worked out before the step into let slot `slot`. Only
  the run form has it: the run fills it in before the step
  (`Entia.Run.work`), and the checks read the condition where it may hold
  or fail (`LExpr.mayHold`). -/
  | value (slot : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A member of a change action's body (SPEC §11). Inside `forEach`, `move`
is a move of a dimension of the loop's entity and acts as a filter. -/
inductive Stmt where
  | move (m : Move)
  | call (action : Nat)
  | line (list dim : Nat) (sources : List Nat) (target : Nat)
  | touch (list : Nat)
  | append (list : Nat)
  | remove (list : Nat)
  | forEach (list : Nat) (body : List Stmt)
  | ite (cond : LExpr) (thn els : List Stmt)
  | fail (name : Name)
  deriving Repr, Inhabited

/-- An action as written (SPEC §11 `Action`). -/
structure LAction where
  name : Name := ""
  delete : Bool := false
  priv : Bool := false
  guard : LExpr := .lit true
  body : List Stmt := []
  deriving Repr

/-- An aggregate as written. `lists` holds, per owned list, the number of
states of each dimension of its entity. -/
structure LAggregate where
  name : Name := ""
  dims : List Dimension
  lists : List (List Nat) := []
  /-- Per owned list and per dimension of its entity, the states marked
  `start` (SPEC §7.1): a new entity is in one of them in every dimension. -/
  lineStarts : List (List (List Nat)) := []
  creates : List Create := []
  actions : List LAction := []
  invariants : List (Name × LExpr) := []
  deriving Repr

/-! ## Layout: where the counts live -/

/-- The count dimensions of one owned list start at `base`, one per tag. A
tag numbers the tuple of the entity's states, the first dimension being the
most significant digit. -/
structure ListLayout where
  base : Nat
  sizes : List Nat
  /-- The start tags: the tags of the entities a new entity may be. -/
  starts : List Nat := [0]
  deriving Repr

def product (ns : List Nat) : Nat := ns.foldl (· * ·) 1

def ListLayout.tags (l : ListLayout) : Nat := product l.sizes

def ListLayout.weight (l : ListLayout) (dim : Nat) : Nat := product (l.sizes.drop (dim + 1))

/-- The state of dimension `dim` in `tag`. -/
def ListLayout.digit (l : ListLayout) (tag dim : Nat) : Nat :=
  match l.sizes[dim]? with
  | some size => if size > 0 then (tag / l.weight dim) % size else 0
  | none => 0

/-- `tag` with dimension `dim` set to `state`. -/
def ListLayout.withDigit (l : ListLayout) (tag dim state : Nat) : Nat :=
  if dim ≥ l.sizes.length then tag
  else tag - l.digit tag dim * l.weight dim + state * l.weight dim

/-- The tag number of an entity (the first dimension is the most
significant digit, §11.2). -/
def ListLayout.tagOf (lay : ListLayout) (states : List Nat) : Nat :=
  (List.range lay.sizes.length).foldl (fun acc d => acc + states.getD d 0 * lay.weight d) 0

/-- Every choice of one element from each list, the first list varying
slowest. -/
def tuples : List (List Nat) → List (List Nat)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (tuples rest).map (x :: ·)

/-- The entities a new entity of an owned list may be: one start state per
dimension (SPEC §7.1, §7.14.3). -/
def LAggregate.startLines (e : LAggregate) (l : Nat) : List (List Nat) :=
  tuples (e.lineStarts.getD l [])

/-- The layout of one owned list: its counts start at `base`, its entity's
dimensions have `sizes` states, and `starts` are their start states. -/
def mkLayout (base : Nat) (sizes : List Nat) (starts : List (List Nat)) : ListLayout :=
  ⟨base, sizes, (tuples starts).map (ListLayout.tagOf ⟨base, sizes, []⟩)⟩

def layoutFrom : Nat → List (List Nat) → List (List (List Nat)) → List ListLayout
  | _, [], _ => []
  | base, sizes :: rest, starts =>
    mkLayout base sizes (starts.headD []) :: layoutFrom (base + product sizes) rest starts.tail

/-- The layouts of an aggregate's owned lists; counts follow the dimensions. -/
def LAggregate.layout (e : LAggregate) : List ListLayout :=
  layoutFrom e.dims.length e.lists e.lineStarts

/-- The number of dimensions of the lowered aggregate. -/
def LAggregate.total (e : LAggregate) : Nat :=
  e.dims.length + (e.layout.map (·.tags)).foldl (· + ·) 0

/-- Every list of `n` capped counts, in lexicographic order. -/
def vectors : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [0, 1, 2].flatMap fun x => (vectors n).map (x :: ·)

/-! ## Expressions -/

/-- A condition on one entity's own states, read on its tag. -/
def evalTag (list : ListLayout) (tag : Nat) : TagExpr → Bool
  | .is d ss => ss.contains (list.digit tag d)
  | .not e => !(evalTag list tag e)
  | .and a b => evalTag list tag a && evalTag list tag b
  | .or a b => evalTag list tag a || evalTag list tag b
  | .lit b => b

/-- §7.14.5 on counts: `all` means no entity outside the states, `any` means
some entity inside them. A loop atom outside `for each` reads as false. -/
def lowerExpr (lay : List ListLayout) : LExpr → TagExpr
  | .is d ss => .is d ss
  | .not e => .not (lowerExpr lay e)
  | .and a b => .and (lowerExpr lay a) (lowerExpr lay b)
  | .or a b => .or (lowerExpr lay a) (lowerExpr lay b)
  | .lit b => .lit b
  | .all l d ss =>
    match lay[l]? with
    | some list =>
      ((List.range list.tags).filter fun t => !ss.contains (list.digit t d)).foldl
        (fun acc t => .and acc (.is (list.base + t) [0])) (.lit true)
    | none => .lit true
  | .any l d ss =>
    match lay[l]? with
    | some list =>
      ((List.range list.tags).filter fun t => ss.contains (list.digit t d)).foldl
        (fun acc t => .or acc (.is (list.base + t) [1, 2])) (.lit false)
    | none => .lit false
  | .each l p =>
    match lay[l]? with
    | some list =>
      ((List.range list.tags).filter fun t => !evalTag list t p).foldl
        (fun acc t => .and acc (.is (list.base + t) [0])) (.lit true)
    | none => .lit true
  | .line _ _ => .lit false
  | .sub _ _ _ _ => .lit false
  | .data _ _ => .lit false
  | .value _ => .lit false

/-- A condition with its parts on data (`value`, §7.7.1) taken as `high`
asks, by where they stand: `true` where they may make it hold
(`c.bound true` holds wherever `c` may), `false` where they may make it
fail (`c.bound false` fails wherever `c` may). A condition without them is
itself (`LExpr.bound_wf`). -/
def LExpr.bound (high : Bool) : LExpr → LExpr
  | .value _ => .lit high
  | .not e => .not (e.bound (!high))
  | .and a b => .and (a.bound high) (b.bound high)
  | .or a b => .or (a.bound high) (b.bound high)
  | e => e

/-! ## Branch paths -/

/-- A member of a body after calls are pasted in and branches are chosen. -/
inductive Leaf where
  | require (g : TagExpr)
  | move (m : Move)
  | line (list dim : Nat) (sources : List Nat) (target : Nat)
  | touch (list : Nat)
  | append (list : Nat)
  | remove (list : Nat)
  | each (list : Nat) (body : List Stmt)
  deriving Repr, Inhabited

/-- Every `p ++ q`, `p` varying slowest. -/
def cross {α : Type} (ps qs : List (List α)) : List (List α) :=
  ps.flatMap fun p => qs.map fun q => p ++ q

mutual
/-- The branch paths of one member (§7.14.6): one list of leaves per way
through its `if`s that does not reach `fail`. A call that is not a top-level
member is no change (the front end reserves it, `E0900`). -/
def stmtPaths (lay : List ListLayout) : Stmt → List (List Leaf)
  | .move m => [[.move m]]
  | .call _ => [[]]
  | .line l d ss t => [[.line l d ss t]]
  | .touch l => [[.touch l]]
  | .append l => [[.append l]]
  | .remove l => [[.remove l]]
  | .forEach l body => [[.each l body]]
  -- `then` where the condition may hold, `else` where it may fail: with
  -- parts on data, both may (§7.7.1).
  | .ite c thn els =>
    (bodyPaths lay thn).map (Leaf.require (lowerExpr lay (c.bound true)) :: ·) ++
      (bodyPaths lay els).map (Leaf.require (.not (lowerExpr lay (c.bound false))) :: ·)
  | .fail _ => []

def bodyPaths (lay : List ListLayout) : List Stmt → List (List Leaf)
  | [] => [[]]
  | s :: rest => cross (stmtPaths lay s) (bodyPaths lay rest)
end

/-- The branch paths of a body with the calls among its top-level members
pasted in (§7.13.3): a call contributes the callee's guard and the callee's
paths. `fuel` bounds the call depth; the front end rejects call cycles. -/
def topPaths (acts : List LAction) (lay : List ListLayout) : Nat → List Stmt → List (List Leaf)
  | _, [] => [[]]
  | 0, s :: rest =>
    match s with
    | .call _ => topPaths acts lay 0 rest
    | s => cross (stmtPaths lay s) (topPaths acts lay 0 rest)
  | fuel + 1, s :: rest =>
    match s with
    | .call k =>
      match acts[k]? with
      | some callee =>
        cross ((topPaths acts lay fuel callee.body).map
            (Leaf.require (lowerExpr lay callee.guard) :: ·))
          (topPaths acts lay (fuel + 1) rest)
      | none => topPaths acts lay (fuel + 1) rest
    | s => cross (stmtPaths lay s) (topPaths acts lay (fuel + 1) rest)

/-! ## Pieces: the flat alternatives of one path -/

/-- One alternative of a leaf, or of a path so far: moves and guards. -/
structure Piece where
  moves : List Move := []
  guards : List TagExpr := []
  deriving Repr, Inhabited

def Piece.join (a b : Piece) : Piece := ⟨a.moves ++ b.moves, a.guards ++ b.guards⟩

/-- The three ways one entity leaves a count: the only one, one of many
leaving one, one of many leaving many. -/
def leave (d : Nat) : List Move := [⟨d, [1], 0⟩, ⟨d, [2], 1⟩, ⟨d, [2], 2⟩]

/-- The two ways one entity joins a count. -/
def arrive (d : Nat) : List Move := [⟨d, [0], 1⟩, ⟨d, [1, 2], 2⟩]

/-- §7.14.3: the members of one list along a path address one entity. An
entity of any tag that every move's sources allow moves to the tag with the
targets set. -/
def byKey (lay : List ListLayout) (l : Nat) (path : List Leaf) : List Piece :=
  match lay[l]? with
  | none => [{}]
  | some list =>
    let group : List (Nat × List Nat × Nat) := path.filterMap fun leaf =>
      match leaf with
      | .line l' d ss t => if l' = l then some (d, ss, t) else none
      | _ => none
    (List.range list.tags).flatMap fun s =>
      if group.all fun (d, ss, _) => ss.contains (list.digit s d) then
        let t := group.foldl (fun t (d, _, target) => list.withDigit t d target) s
        if t = s then [{ guards := [.is (list.base + s) [1, 2]] }]
        else (leave (list.base + s)).flatMap fun source =>
          (arrive (list.base + t)).map fun target => { moves := [source, target] }
      else []

/-- A condition inside `for each`, once per truth value of its
aggregate-level atoms (the first atom varies slowest, true first): the atoms
as assumed, and the condition with them replaced by literals. -/
def condVariants : LExpr → List (List LExpr × LExpr)
  | .is d ss => [([.is d ss], .lit true), ([.not (.is d ss)], .lit false)]
  | .all l d ss => [([.all l d ss], .lit true), ([.not (.all l d ss)], .lit false)]
  | .any l d ss => [([.any l d ss], .lit true), ([.not (.any l d ss)], .lit false)]
  | .each l p => [([.each l p], .lit true), ([.not (.each l p)], .lit false)]
  | .line d ss => [([], .line d ss)]
  | .sub a l d ss => [([], .sub a l d ss)]
  | .data l p => [([], .data l p)]
  | .value k => [([], .value k)]
  | .lit b => [([], .lit b)]
  | .not e => (condVariants e).map fun (g, c) => (g, .not c)
  | .and a b => (condVariants a).flatMap fun (ga, ca) =>
      (condVariants b).map fun (gb, cb) => (ga ++ gb, .and ca cb)
  | .or a b => (condVariants a).flatMap fun (ga, ca) =>
      (condVariants b).map fun (gb, cb) => (ga ++ gb, .or ca cb)

mutual
def stmtVariants : Stmt → List (List LExpr × Stmt)
  | .ite c thn els =>
    (condVariants c).flatMap fun (gc, c') =>
      (bodyVariants thn).flatMap fun (ga, a) =>
        (bodyVariants els).map fun (gb, b) => (gc ++ ga ++ gb, .ite c' a b)
  | s => [([], s)]

/-- The body of a `for each`, once per truth value of the aggregate-level
atoms of its conditions. -/
def bodyVariants : List Stmt → List (List LExpr × List Stmt)
  | [] => [([], [])]
  | s :: rest =>
    (stmtVariants s).flatMap fun (h, s') =>
      (bodyVariants rest).map fun (g, stmts) => (h ++ g, s' :: stmts)
end

/-- A condition that reads only the loop's entity, on an entity with `tag`. -/
def evalLine (list : ListLayout) (tag : Nat) : LExpr → Bool
  | .line d ss => ss.contains (list.digit tag d)
  | .lit b => b
  | .not e => !(evalLine list tag e)
  | .and a b => evalLine list tag a && evalLine list tag b
  | .or a b => evalLine list tag a || evalLine list tag b
  | _ => false

/-- The condition with its `sub` atoms (§7.14.10), `data` atoms (§7.56) and
`value` atoms (§7.7.1), which the tags do not decide, replaced by the values
`o` gives them. -/
def LExpr.fill (o : LExpr → Bool) : LExpr → LExpr
  | .sub a l d ss => .lit (o (.sub a l d ss))
  | .data l p => .lit (o (.data l p))
  | .value k => .lit (o (.value k))
  | .not e => .not (e.fill o)
  | .and a b => .and (a.fill o) (b.fill o)
  | .or a b => .or (a.fill o) (b.fill o)
  | .is d ss => .is d ss
  | .lit b => .lit b
  | .all l d ss => .all l d ss
  | .any l d ss => .any l d ss
  | .each l p => .each l p
  | .line d ss => .line d ss

mutual
def runStmt (list : ListLayout) (tag : Nat) (o : LExpr → Bool) : Stmt → Nat → Option Nat
  | .move m, current =>
    if m.sources.contains (list.digit tag m.dim) then
      some (list.withDigit current m.dim m.target)
    else some current
  | .ite c thn els, current =>
    if evalLine list tag (c.fill o) then runBody list tag o thn current
    else runBody list tag o els current
  | .fail _, _ => none
  | _, current => some current

/-- What a `for each` body does to an entity with `tag`: its new tag, or
`none` when it reaches `fail`. Moves and conditions read the tag before the
step (§7.14.4); `o` gives the `sub` atoms. -/
def runBody (list : ListLayout) (tag : Nat) (o : LExpr → Bool) : List Stmt → Nat → Option Nat
  | [], current => some current
  | s :: rest, current =>
    match runStmt list tag o s current with
    | some next => runBody list tag o rest next
    | none => none
end

/-- The `sub`, `data` and `value` atoms of a condition, in order. -/
def LExpr.subs : LExpr → List LExpr
  | .sub a l d ss => [.sub a l d ss]
  | .data l p => [.data l p]
  | .value k => [.value k]
  | .not e => e.subs
  | .and a b => a.subs ++ b.subs
  | .or a b => a.subs ++ b.subs
  | .is _ _ | .lit _ | .all _ _ _ | .any _ _ _ | .each _ _ | .line _ _ => []

mutual
def stmtSubs : Stmt → List LExpr
  | .ite c thn els => c.subs ++ bodySubs thn ++ bodySubs els
  | _ => []

/-- The `sub` atoms of the conditions of a `for each` body, in order. -/
def bodySubs : List Stmt → List LExpr
  | [] => []
  | s :: rest => stmtSubs s ++ bodySubs rest
end

/-- The elements of a list without repeats, each where it first occurs. -/
def firsts {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (firsts xs).filter (· ≠ x)

/-- Every way the atoms `atoms` can go (each true or false; any other atom
is false), the first atom varying fastest, false first. -/
def oracles : List LExpr → List (LExpr → Bool)
  | [] => [fun _ => false]
  | a :: rest => (oracles rest).flatMap fun v =>
    [fun e => if e = a then false else v e, fun e => if e = a then true else v e]

/-- The outcomes of a `for each` body on an entity with `tag`: the tag it
ends in, or `none` for `fail`, one per way its `sub` atoms can go, without
repeats. -/
def eachOutcomes (list : ListLayout) (pure : List Stmt) (tag : Nat) : List (Option Nat) :=
  firsts ((oracles (firsts (bodySubs pure))).map fun o => runBody list tag o pure tag)

/-- Some outcome of `tag` moves the entity to another tag. -/
def eachMoves (list : ListLayout) (pure : List Stmt) (tag : Nat) : Bool :=
  (eachOutcomes list pure tag).any fun o =>
    match o with
    | some u => u != tag
    | none => false

/-- The tags that may gain or lose entities, in increasing order. -/
def eachTouched (list : ListLayout) (pure : List Stmt) : List Nat :=
  (List.range list.tags).filter fun t =>
    eachMoves list pure t || (List.range list.tags).any fun u =>
      eachMoves list pure u && (eachOutcomes list pure u).any fun o => o == some t && u != t

/-- The classes that get a count: every outcome of every touched tag. -/
def eachCounted (list : ListLayout) (pure : List Stmt) : List (Nat × Option Nat) :=
  (eachTouched list pure).flatMap fun t => (eachOutcomes list pure t).map fun o => (t, o)

/-- One piece of a `for each` variant for capped counts of the classes. -/
def eachPiece (lay : List ListLayout) (list : ListLayout) (atoms : List LExpr)
    (pure : List Stmt) (counts : List Nat) : Piece :=
  let classes := (eachCounted list pure).zip counts
  { guards := atoms.map (lowerExpr lay) ++
      ((List.range list.tags).filter fun t => (eachOutcomes list pure t).all Option.isNone).map
        fun t => TagExpr.is (list.base + t) [0],
    moves := (eachTouched list pure).map fun t =>
      ⟨list.base + t,
        [min 2 ((classes.filter fun (c, _) => c.1 == t).map (·.2)).sum],
        min 2 ((classes.filter fun (c, _) => c.2.getD c.1 == t).map (·.2)).sum⟩ }

/-- Counts that put entities on a way that fails, while their tag may also
go another way: such a run fails. -/
def eachFails (list : ListLayout) (pure : List Stmt) (counts : List Nat) : Bool :=
  ((eachCounted list pure).zip counts).any fun (c, k) =>
    c.2.isNone && 0 < k && (eachOutcomes list pure c.1).any Option.isSome

/-- §7.14.4, §7.14.10: per truth value of the aggregate-level atoms, the
outcomes of each tag; per variant, one piece for every capped count of the
classes (a touched tag and one of its outcomes). -/
def eachPieces (lay : List ListLayout) (l : Nat) (body : List Stmt) : List Piece :=
  match lay[l]? with
  | none => [{}]
  | some list =>
    (bodyVariants body).flatMap fun (atoms, pure) =>
      ((vectors (eachCounted list pure).length).filter fun counts =>
        !eachFails list pure counts).map (eachPiece lay list atoms pure)

/-- The alternatives of one leaf. The members that address one entity by
key are handled together where the first of them stands (`done`). -/
def leafPieces (lay : List ListLayout) (path : List Leaf) (done : List Nat) :
    Leaf → List Piece × List Nat
  | .require g => ([{ guards := [g] }], done)
  | .move m => ([{ moves := [m] }], done)
  | .append l =>
    match lay[l]? with
    | some list =>
      ((list.starts.flatMap fun s => arrive (list.base + s)).map fun m => { moves := [m] }, done)
    | none => ([{}], done)
  | .remove l =>
    match lay[l]? with
    | some list =>
      ((List.range list.tags).flatMap fun t =>
        (leave (list.base + t)).map fun m => { moves := [m] }, done)
    | none => ([{}], done)
  | .line l _ _ _ => if done.contains l then ([{}], done) else (byKey lay l path, l :: done)
  | .touch l => if done.contains l then ([{}], done) else (byKey lay l path, l :: done)
  | .each l body => (eachPieces lay l body, done)

def piecesFrom (lay : List ListLayout) (path : List Leaf) :
    List Leaf → List Nat → List Piece → List Piece
  | [], _, acc => acc
  | leaf :: rest, done, acc =>
    let (options, done') := leafPieces lay path done leaf
    piecesFrom lay path rest done' (acc.flatMap fun a => options.map fun b => a.join b)

/-- The pieces of one branch path: every combination of one alternative per
leaf, the first leaf varying slowest. -/
def pieces (lay : List ListLayout) (path : List Leaf) : List Piece :=
  piecesFrom lay path path [] [{}]

/-! ## The lowered aggregate -/

/-- The flat actions of one action as written, in variant order. A private
action has none: it is never a step (§7.13.5). -/
def LAggregate.steps (e : LAggregate) (a : LAction) : List Action :=
  let lay := e.layout
  let guard := lowerExpr lay a.guard
  if a.priv then []
  else if a.delete then [{ name := a.name, delete := true, guard }]
  else
    (topPaths e.actions lay e.actions.length a.body).flatMap fun path =>
      (pieces lay (Leaf.require guard :: path)).map fun piece =>
        { name := a.name,
          moves := piece.moves,
          guard := piece.guards.foldl (fun acc g => .and acc g) (.lit true) }

/-- Every step with the action it came from and its variant number. -/
def LAggregate.origins (e : LAggregate) : List (Nat × Nat) :=
  e.actions.zipIdx.flatMap fun (a, k) => (List.range (e.steps a).length).map fun j => (k, j)

/-- The counts a new aggregate may start one owned list with: none, one or
many entities in each start tag and none in any other tag. -/
def ListLayout.initBlocks (list : ListLayout) : List (List Nat) :=
  (vectors list.tags).filter fun b =>
    (List.range list.tags).all fun t => list.starts.contains t || b.getD t 0 == 0

/-- The counts of all owned lists, the first list varying slowest. -/
def initCounts : List ListLayout → List (List Nat)
  | [] => [[]]
  | list :: rest => cross list.initBlocks (initCounts rest)

/-- §7.14.7: a `new` action starts every owned list with none, one or many
entities in each start tag; the last list varies fastest. -/
def LAggregate.starts (e : LAggregate) : List Create :=
  e.creates.flatMap fun c =>
    (initCounts e.layout).map fun counts => { name := c.name, start := c.start ++ counts }

def countDimension : Dimension := ⟨"", [⟨"none", []⟩, ⟨"one", []⟩, ⟨"many", []⟩]⟩

/-- SPEC §11.2: the ordinary aggregate the model checker runs on. -/
def LAggregate.lower (e : LAggregate) : AggregateDecl :=
  { name := e.name,
    dims := e.dims ++ List.replicate (e.total - e.dims.length) countDimension,
    creates := e.starts,
    actions := e.actions.flatMap e.steps,
    invariants := e.invariants.map fun (name, expr) => ⟨name, lowerExpr e.layout expr⟩ }

/-- One in-range state per dimension; `sizes` are the numbers of states. -/
def Within (sizes : List Nat) (states : List Nat) : Prop :=
  states.length = sizes.length ∧
    ∀ (d : Nat) (h : d < states.length) (h' : d < sizes.length), states[d] < sizes[d]

/-! ## Well-formedness

What the front end guarantees about an aggregate as written. `lower_wf`
(proved in `Lowering.lean`) says that lowering such an aggregate gives a
well-formed `AggregateDecl`, which is what `check_sound`, `check_complete`
and `counterexample_valid` assume. -/

/-- Every dimension a condition on one entity mentions is one of the
entity's. -/
def TagExpr.DimsIn (sizes : List Nat) : TagExpr → Prop
  | .is d _ => d < sizes.length
  | .not e => e.DimsIn sizes
  | .and a b => a.DimsIn sizes ∧ b.DimsIn sizes
  | .or a b => a.DimsIn sizes ∧ b.DimsIn sizes
  | .lit _ => True

/-- Every index an expression mentions is in range. `line`: the dimension
sizes of the loop's entity, inside `for each`. -/
def LExpr.WfIn (e : LAggregate) (line : Option (List Nat)) : LExpr → Prop
  | .is d ss => ∃ h : d < e.dims.length, ∀ s ∈ ss, s < e.dims[d].states.length
  | .not a => a.WfIn e line
  | .and a b => a.WfIn e line ∧ b.WfIn e line
  | .or a b => a.WfIn e line ∧ b.WfIn e line
  | .lit _ => True
  | .all l d ss => ∃ sizes ∈ e.lists[l]?, ∃ n ∈ sizes[d]?, ∀ s ∈ ss, s < n
  | .any l d ss => ∃ sizes ∈ e.lists[l]?, ∃ n ∈ sizes[d]?, ∀ s ∈ ss, s < n
  | .each l p => ∃ sizes ∈ e.lists[l]?, p.DimsIn sizes
  | .line d ss => ∃ sizes ∈ line, ∃ n ∈ sizes[d]?, ∀ s ∈ ss, s < n
  | .sub _ _ _ _ => line.isSome
  | .data _ _ => line.isSome
  | .value _ => False

theorem LExpr.bound_wf {e : LAggregate} {line : Option (List Nat)} :
    ∀ (c : LExpr), c.WfIn e line → ∀ high, c.bound high = c
  | .not a, h, high => by simp [LExpr.bound, LExpr.bound_wf a h (!high)]
  | .and a b, h, high => by
    simp [LExpr.bound, LExpr.bound_wf a h.1 high, LExpr.bound_wf b h.2 high]
  | .or a b, h, high => by
    simp [LExpr.bound, LExpr.bound_wf a h.1 high, LExpr.bound_wf b h.2 high]
  | .value _, h, _ => absurd h id
  | .is _ _, _, _ | .lit _, _, _ | .all _ _ _, _, _ | .any _ _ _, _, _ | .each _ _, _, _
  | .line _ _, _, _ | .sub _ _ _ _, _, _ | .data _ _, _, _ => rfl

mutual
def Stmt.WfIn (e : LAggregate) (line : Option (List Nat)) : Stmt → Prop
  | .move m =>
    match line with
    | none => m.WfIn e.dims
    | some sizes => ∃ n ∈ sizes[m.dim]?, m.target < n ∧ ∀ s ∈ m.sources, s < n
  | .call k => k < e.actions.length
  | .line l d ss t => ∃ sizes ∈ e.lists[l]?, ∃ n ∈ sizes[d]?, t < n ∧ ∀ s ∈ ss, s < n
  | .touch l => l < e.lists.length
  | .append l => l < e.lists.length
  | .remove l => l < e.lists.length
  | .forEach l body => ∃ sizes ∈ e.lists[l]?, Stmt.AllWfIn e (some sizes) body
  | .ite c thn els => c.WfIn e line ∧ Stmt.AllWfIn e line thn ∧ Stmt.AllWfIn e line els
  | .fail _ => True

def Stmt.AllWfIn (e : LAggregate) (line : Option (List Nat)) : List Stmt → Prop
  | [] => True
  | s :: rest => s.WfIn e line ∧ Stmt.AllWfIn e line rest
end

/-- Well-formed aggregate as written: what the front end guarantees before
lowering (SPEC §6.1, §7.1, §7.3, §7.12, §7.14). -/
def LAggregate.Wf (e : LAggregate) : Prop :=
  (∀ d ∈ e.dims, d.states ≠ []) ∧
  (∀ sizes ∈ e.lists, ∀ n ∈ sizes, 0 < n) ∧
  (∀ a ∈ e.actions, a.guard.WfIn e none ∧ Stmt.AllWfIn e none a.body) ∧
  (∀ c ∈ e.creates, c.start.length = e.dims.length ∧
    ∀ (i : Nat) (h : i < c.start.length) (h' : i < e.dims.length),
      c.start[i] < e.dims[i].states.length) ∧
  (∀ inv ∈ e.invariants, inv.2.WfIn e none) ∧
  (e.invariants.map (·.1)).Nodup ∧
  (∀ (l : Nat) (sizes : List Nat), e.lists[l]? = some sizes →
    ∀ x ∈ e.startLines l, Within sizes x)

end Entia.Core
