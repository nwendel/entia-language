import Entia.Core.Lines

/-!
# Whole actions on real lists of entity tags (SPEC.md §7.14, §11.2)

The middle layer between running code and the model checker. A **tag
state** keeps of an aggregate only what the checker reasons about: its tags
and, per owned list, the tag of every entity, in list order. No fields, no
keys. `TStmt` and `TBody` give the meaning of a body as written (Core v3
`Stmt`, calls already pasted in) on tag states:

* running code refines it: `exec_tags` in `RunProofs.lean` (proved);
* the model checker's lowered aggregate simulates it on capped counts:
  `lower_init`, `lower_expr` and `lower_steps` below. These three are the
  E5 obligation "the lowering is the counted semantics for whole actions"
  (PLAN.md), now stated. They are OPEN (`sorry`) and are tested instead:
  `entia-ref --audit run` checks them on every aggregate a run produces.

TRUSTED DEFINITIONS (until the three obligations are proved, after which
this layer cancels out): `TState`, `LExpr.evalT`, `eachBody`, `TStmt`,
`TBody`, `TStep`, `TState.alpha`, `LAction.Linear`.
-/

namespace Entia.Core

/-- An aggregate without its data: its tags and, per owned list, the states
of every entity (one per dimension), in list order. -/
structure TState where
  tags : AbsState
  lists : Nat → List (List Nat)

def TState.setTag (c : TState) (d s : Nat) : TState := { c with tags := c.tags.set d s }

def TState.setList (c : TState) (l : Nat) (items : List (List Nat)) : TState :=
  { c with lists := fun k => if k = l then items else c.lists k }

/-- §7.7, §7.14.5 on a tag state; `line` is the loop's entity. -/
def LExpr.evalT (t : TState) (line : Option (List Nat)) : LExpr → Bool
  | .is d ss => ss.contains (t.tags.getD d 0)
  | .not e => !(e.evalT t line)
  | .and a b => a.evalT t line && b.evalT t line
  | .or a b => a.evalT t line || b.evalT t line
  | .lit b => b
  | .all l d ss => (t.lists l).all fun e => ss.contains (e.getD d 0)
  | .any l d ss => (t.lists l).any fun e => ss.contains (e.getD d 0)
  | .line d ss =>
    match line with
    | some e => ss.contains (e.getD d 0)
    | none => false

mutual
/-- One member of a `for each` body on one entity (§7.14.4): a move is a
filter that reads the entity before the step; `none` is `fail`. -/
def eachStmt (t : TState) (before : List Nat) : Stmt → List Nat → Option (List Nat)
  | .move m, cur =>
    if m.sources.contains (before.getD m.dim 0) then some (cur.set m.dim m.target) else some cur
  | .ite c thn els, cur =>
    if c.evalT t (some before) then eachBody t before thn cur else eachBody t before els cur
  | .fail _, _ => none
  | _, cur => some cur

def eachBody (t : TState) (before : List Nat) : List Stmt → List Nat → Option (List Nat)
  | [], cur => some cur
  | s :: rest, cur =>
    match eachStmt t before s cur with
    | some next => eachBody t before rest next
    | none => none
end

/-- A `for each` over a whole list: every entity independently. -/
def eachAll (t : TState) (body : List Stmt) : List (List Nat) → Option (List (List Nat))
  | [] => some []
  | e :: rest =>
    match eachBody t e body e with
    | none => none
    | some e' =>
      match eachAll t body rest with
      | none => none
      | some done => some (e' :: done)

mutual
/-- One member of a body. `t` is the state before the step, which every
condition, source and list is read from (§7.13.3); the second state is the
result so far. `pick l` is the position of the one entity that the members
by key of list `l` address (§7.14.3); `dims l` the number of dimensions of
the entities of list `l`. There is no rule for `fail` and none for a
failing requirement: a failed action is not a step (§7.15). -/
inductive TStmt (t : TState) (pick dims : Nat → Nat) : Stmt → TState → TState → Prop where
  | move (m : Move) (c : TState) :
      m.sources.contains (t.tags.getD m.dim 0) = true →
      TStmt t pick dims (.move m) c (c.setTag m.dim m.target)
  | line (l d : Nat) (ss : List Nat) (target : Nat) (c : TState) :
      pick l < (t.lists l).length →
      ss.contains (((t.lists l).getD (pick l) []).getD d 0) = true →
      TStmt t pick dims (.line l d ss target) c
        (c.setList l ((c.lists l).set (pick l) (((c.lists l).getD (pick l) []).set d target)))
  | touch (l : Nat) (c : TState) :
      pick l < (t.lists l).length → TStmt t pick dims (.touch l) c c
  | append (l : Nat) (c : TState) :
      TStmt t pick dims (.append l) c (c.setList l (t.lists l ++ [List.replicate (dims l) 0]))
  | remove (l i : Nat) (c : TState) :
      i < (t.lists l).length →
      TStmt t pick dims (.remove l) c (c.setList l ((t.lists l).eraseIdx i))
  | forEach (l : Nat) (body : List Stmt) (items : List (List Nat)) (c : TState) :
      eachAll t body (t.lists l) = some items →
      TStmt t pick dims (.forEach l body) c (c.setList l items)
  | iteThen (cond : LExpr) (thn els : List Stmt) (c c' : TState) :
      cond.evalT t none = true → TBody t pick dims thn c c' →
      TStmt t pick dims (.ite cond thn els) c c'
  | iteElse (cond : LExpr) (thn els : List Stmt) (c c' : TState) :
      cond.evalT t none = false → TBody t pick dims els c c' →
      TStmt t pick dims (.ite cond thn els) c c'

inductive TBody (t : TState) (pick dims : Nat → Nat) : List Stmt → TState → TState → Prop where
  | nil (c : TState) : TBody t pick dims [] c c
  | cons (s : Stmt) (rest : List Stmt) (c c' c'' : TState) :
      TStmt t pick dims s c c' → TBody t pick dims rest c' c'' →
      TBody t pick dims (s :: rest) c c''
end

/-- A successful run of a whole change action on tag states: its guard
holds and its body, read from `t`, builds `t'`. -/
def TStep (dims : Nat → Nat) (a : LAction) (t t' : TState) : Prop :=
  a.guard.evalT t none = true ∧ ∃ pick, TBody t pick dims a.body t t'

/-! ## The abstraction to capped counts -/

/-- The tag number of an entity (the first dimension is the most
significant digit, §11.2). -/
def ListLayout.tagOf (lay : ListLayout) (states : List Nat) : Nat :=
  (List.range lay.sizes.length).foldl (fun acc d => acc + states.getD d 0 * lay.weight d) 0

/-- The abstract state of the lowered aggregate (§11.2): the tags, then per
owned list and per entity tag the capped number of entities with that tag. -/
def TState.alpha (e : LAggregate) (t : TState) : AbsState :=
  t.tags ++ e.layout.zipIdx.flatMap fun (lay, l) =>
    (List.range lay.tags).map fun tag =>
      min 2 ((t.lists l).countP fun states => lay.tagOf states == tag)

/-- One in-range state per dimension; `sizes` are the numbers of states. -/
def Within (sizes : List Nat) (states : List Nat) : Prop :=
  states.length = sizes.length ∧
    ∀ (d : Nat) (h : d < states.length) (h' : d < sizes.length), states[d] < sizes[d]

/-- A well-formed tag state: every tag in range, every entity with one
in-range state per dimension. -/
def TState.Wf (e : LAggregate) (t : TState) : Prop :=
  Within (e.dims.map (·.states.length)) t.tags ∧
  ∀ (l : Nat) (sizes : List Nat), e.lists[l]? = some sizes → ∀ x ∈ t.lists l, Within sizes x

/-! ## What the front end guarantees about one action (§7.12.3, §7.14.3) -/

/-- The owned lists a leaf changes as a whole. -/
def Leaf.whole : Leaf → List Nat
  | .append l => [l]
  | .remove l => [l]
  | .each l _ => [l]
  | _ => []

/-- The owned lists a leaf changes by key. -/
def Leaf.keyed : Leaf → List Nat
  | .line l _ _ _ => [l]
  | .touch l => [l]
  | _ => []

/-- `E0222` along one branch path: a dimension moves at most once; an owned
list is changed by key, or by one `append`, one `remove` or one `for each`;
by key, each dimension of the entity moves at most once. -/
def pathLinear (path : List Leaf) : Prop :=
  (path.filterMap fun leaf => match leaf with | .move m => some m.dim | _ => none).Nodup ∧
  (path.flatMap Leaf.whole).Nodup ∧
  (∀ l ∈ path.flatMap Leaf.keyed, l ∉ path.flatMap Leaf.whole) ∧
  (path.filterMap fun leaf => match leaf with | .line l d _ _ => some (l, d) | _ => none).Nodup

mutual
/-- Inside `for each`: the moves of one dimension along one branch path have
disjoint sources (§7.14.4), so at most one of them changes an entity. This
is stated on the body as a whole: all moves of a dimension, whichever
branch they are in (stronger than the front end's rule, and enough). -/
def eachMoves : Stmt → List Move
  | .move m => [m]
  | .ite _ thn els => eachMovesAll thn ++ eachMovesAll els
  | _ => []

def eachMovesAll : List Stmt → List Move
  | [] => []
  | s :: rest => eachMoves s ++ eachMovesAll rest
end

mutual
def Stmt.noCalls : Stmt → Bool
  | .call _ => false
  | .forEach _ body => Stmt.noCallsAll body
  | .ite _ thn els => Stmt.noCallsAll thn && Stmt.noCallsAll els
  | _ => true

def Stmt.noCallsAll : List Stmt → Bool
  | [] => true
  | s :: rest => s.noCalls && Stmt.noCallsAll rest
end

/-- An action in the form the run form has it (calls pasted in, §7.13.3)
that obeys `E0222` on every branch path. -/
def LAction.Linear (e : LAggregate) (a : LAction) : Prop :=
  Stmt.noCallsAll a.body = true ∧ ∀ path ∈ bodyPaths e.layout a.body, pathLinear path

/-! ## The lowering simulates whole actions (OPEN OBLIGATIONS, E5/W1b)

`OwnedLines.lean` proves the simulation per operation (`LineOp.sim`,
`alpha_map`, `all_iff`, `any_iff`). What is missing is the composition for
whole actions through the encoding of `Lines.lean` (tags as mixed-radix
numbers, counts as dimensions, one flat action per piece). Stated here;
tested by `entia-ref --audit run` on every conformance run case and on the
random commands of `crates/entia_cli/tests/run_differential.rs`. -/

/-- OPEN: a `new` action with any number of entities, all in the start tag,
is one of the lowered initial states (§7.14.7). -/
theorem lower_init (e : LAggregate) (_hw : e.Wf) (c : Create) (_hc : c ∈ e.creates)
    (t : TState) (_htags : t.tags = c.start)
    (_hstart : ∀ (l : Nat) (sizes : List Nat), e.lists[l]? = some sizes →
      ∀ x ∈ t.lists l, x = List.replicate sizes.length 0) :
    t.alpha e ∈ e.lower.initials := by
  sorry

/-- OPEN: the lowered expression reads the capped counts exactly as the
expression reads the real lists (§7.14.5). -/
theorem lower_expr (e : LAggregate) (_hw : e.Wf) (x : LExpr) (_hx : x.WfIn e none)
    (t : TState) (_ht : t.Wf e) :
    (lowerExpr e.layout x).eval (t.alpha e) = x.evalT t none := by
  sorry

/-- OPEN (`lower_steps`, PLAN.md E5): a successful run of a public change
action on real lists is one step of the lowered aggregate on capped counts
(§11.2). -/
theorem lower_steps (e : LAggregate) (_hw : e.Wf) (a : LAction) (_ha : a ∈ e.actions)
    (_hpub : a.priv = false) (_hchange : a.delete = false) (_hlin : a.Linear e)
    (t t' : TState) (_ht : t.Wf e)
    (_hstep : TStep (fun l => (e.lists.getD l []).length) a t t') :
    Step e.lower (t.alpha e) (t'.alpha e) := by
  sorry

end Entia.Core
