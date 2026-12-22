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
  `lower_init`, `lower_expr` and `lower_steps` in `Lowering.lean` (proved).
  These three are the E5 obligation "the lowering is the counted semantics
  for whole actions" (PLAN.md).

DEFINITIONS (this layer cancels out between `exec_tags` and `lower_steps`;
it is trusted only as far as one reads those two statements on their own): `TState`, `LExpr.evalT`, `eachBody`, `TStmt`,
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

/-- §7.7, §7.14.5 on a tag state; `line` is the loop's entity. The `sub`
atoms on its own lists (§7.14.10), which its tag does not decide, are
filled in before (`LExpr.fill`). -/
def LExpr.evalT (t : TState) (line : Option (List Nat)) : LExpr → Bool
  | .is d ss => ss.contains (t.tags.getD d 0)
  | .not e => !(e.evalT t line)
  | .and a b => a.evalT t line && b.evalT t line
  | .or a b => a.evalT t line || b.evalT t line
  | .lit b => b
  | .all l d ss => (t.lists l).all fun e => ss.contains (e.getD d 0)
  | .any l d ss => (t.lists l).any fun e => ss.contains (e.getD d 0)
  | .each l p => (t.lists l).all fun e => p.eval e
  | .line d ss =>
    match line with
    | some e => ss.contains (e.getD d 0)
    | none => false
  | .sub _ _ _ _ => false
  | .data _ _ => false
  | .value _ => false

mutual
/-- One member of a `for each` body on one entity (§7.14.4): a move is a
filter that reads the entity before the step; `none` is `fail`. `o` gives
the `sub` atoms of this entity. -/
def eachStmt (t : TState) (before : List Nat) (o : LExpr → Bool) :
    Stmt → List Nat → Option (List Nat)
  | .move m, cur =>
    if m.sources.contains (before.getD m.dim 0) then some (cur.set m.dim m.target) else some cur
  | .ite c thn els, cur =>
    if (c.fill o).evalT t (some before) then eachBody t before o thn cur
    else eachBody t before o els cur
  | .fail _, _ => none
  | _, cur => some cur

def eachBody (t : TState) (before : List Nat) (o : LExpr → Bool) :
    List Stmt → List Nat → Option (List Nat)
  | [], cur => some cur
  | s :: rest, cur =>
    match eachStmt t before o s cur with
    | some next => eachBody t before o rest next
    | none => none
end

/-- A `for each` over a whole list: every entity independently; `O i` gives
the `sub` atoms of the `i`-th entity. -/
def eachAll (t : TState) (body : List Stmt) (O : Nat → LExpr → Bool) :
    List (List Nat) → Option (List (List Nat))
  | [] => some []
  | e :: rest =>
    match eachBody t e (O 0) body e with
    | none => none
    | some e' =>
      match eachAll t body (fun i => O (i + 1)) rest with
      | none => none
      | some done => some (e' :: done)

mutual
/-- One member of a body. `t` is the state before the step, which every
condition, source and list is read from (§7.13.3); the second state is the
result so far. `pick l` is the position of the one entity that the members
by key of list `l` address (§7.14.3); `dims l` the entities (one state per
dimension) that a new entity of list `l` may be: one start state per
dimension (§7.1, §7.14.3). There is no rule for `fail` and none for a
failing requirement: a failed action is not a step (§7.15). -/
inductive TStmt (t : TState) (pick : Nat → Nat) (dims : Nat → List (List Nat)) : Stmt → TState → TState → Prop where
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
  | append (l : Nat) (x : List Nat) (c : TState) :
      x ∈ dims l → TStmt t pick dims (.append l) c (c.setList l (t.lists l ++ [x]))
  | remove (l i : Nat) (c : TState) :
      i < (t.lists l).length →
      TStmt t pick dims (.remove l) c (c.setList l ((t.lists l).eraseIdx i))
  | forEach (l : Nat) (body : List Stmt) (O : Nat → LExpr → Bool) (items : List (List Nat))
      (c : TState) :
      eachAll t body O (t.lists l) = some items →
      TStmt t pick dims (.forEach l body) c (c.setList l items)
  | iteThen (cond : LExpr) (thn els : List Stmt) (c c' : TState) :
      cond.evalT t none = true → TBody t pick dims thn c c' →
      TStmt t pick dims (.ite cond thn els) c c'
  | iteElse (cond : LExpr) (thn els : List Stmt) (c c' : TState) :
      cond.evalT t none = false → TBody t pick dims els c c' →
      TStmt t pick dims (.ite cond thn els) c c'

inductive TBody (t : TState) (pick : Nat → Nat) (dims : Nat → List (List Nat)) : List Stmt → TState → TState → Prop where
  | nil (c : TState) : TBody t pick dims [] c c
  | cons (s : Stmt) (rest : List Stmt) (c c' c'' : TState) :
      TStmt t pick dims s c c' → TBody t pick dims rest c' c'' →
      TBody t pick dims (s :: rest) c c''
end

/-- A successful run of a whole change action on tag states: its guard
holds and its body, read from `t`, builds `t'`. -/
def TStep (dims : Nat → List (List Nat)) (a : LAction) (t t' : TState) : Prop :=
  a.guard.evalT t none = true ∧ ∃ pick, TBody t pick dims a.body t t'

/-! ## The abstraction to capped counts -/

/-- The abstract state of the lowered aggregate (§11.2): the tags, then per
owned list and per entity tag the capped number of entities with that tag. -/
def TState.alpha (e : LAggregate) (t : TState) : AbsState :=
  t.tags ++ e.layout.zipIdx.flatMap fun (lay, l) =>
    (List.range lay.tags).map fun tag =>
      min 2 ((t.lists l).countP fun states => lay.tagOf states == tag)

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

/-! ## The lowering simulates whole actions

`lower_init`, `lower_expr` and `lower_steps` (the lowered aggregate has an
initial state for every `new`, reads conditions exactly, and has a step for
every successful run of a whole action) are proved in `Lowering.lean`. -/

end Entia.Core
