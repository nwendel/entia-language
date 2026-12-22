import Entia.Core.Run
import Entia.Core.Lowering
import Entia.Core.Check

/-!
# What is proved about running code (SPEC.md §12.3, W1b)

The executor of `Run.lean` against the model checker's state graph, in two
layers:

1. `exec_tags` (PROVED): a successful run of an action on real data is a
   run of the same action, with its data erased, on tag states
   (`Tags.lean`): running code does to the tags and the owned lists exactly
   what the body as written says, and nothing that depends on the data
   except which entity a key names.
2. The lowered aggregate that the checker explores simulates tag states
   (`lower_init`, `lower_expr`, `lower_steps` and `lower_wf`, PROVED in
   `Lowering.lean`).

On top of these:

* `exec_abstracts` (PROVED): a successful action is one step of the checked
  graph.
* `run_safe` (PROVED): every aggregate a run produces satisfies every
  invariant of an accepted program.
* `exec_preserves_wf` (PROVED): running keeps an aggregate well-formed:
  every state in range, the keys of every owned list distinct, and no key
  in two owned lists of one entity type (`KeysApart`, §7.14.1).
* `fail_unchanged` (PROVED): a failed member ends the run with nothing kept.

Every theorem here is proved outright: `#print axioms` shows only the
standard axioms of Lean.
-/

namespace Entia.Run
open Entia.Core

/-! ## The values of a loop over an owned list of the aggregate -/

/-- An entity of owned list `l` is there only when `l` is an owned list. -/
theorem lt_of_mem_entities {r : RAggregate} {a : AggVal} {l : Nat} {v : Value}
    (h : v ∈ r.entities a l) : l < r.lists.length := by
  unfold RAggregate.entities at h
  split at h
  · rename_i x hx
    exact (List.getElem?_eq_some_iff.1 hx).1
  · simp at h

/-- In a loop over an owned list of the aggregate, the value of an entity
is the one `pickEach` finds (§7.12.13). -/
theorem loopValue_list {r : RAggregate} {a : AggVal} {l : Nat} (h : l < r.lists.length)
    (xs v : Value) : r.loopValue a l xs v = pickEach (r.entities a l) xs.items v := by
  simp [RAggregate.loopValue, h]

/-! ## Erasing the data -/

mutual
/-- A member of `for each` as the checker sees it (Core v3 `Stmt`). -/
def EStmt.erase : EStmt → List Stmt
  | .move d ss t _ => [.move ⟨d, ss, t⟩]
  | .set _ _ => []
  | .setEach _ _l _ => []
  | .ite c thn els => [.ite c (EStmt.eraseAll thn) (EStmt.eraseAll els)]
  | .fail name _ => [.fail name]
  -- A change of the entity's own lists leaves its states as they are; the
  -- level of the inner entity checks it (§7.14.10).
  | .add _ _ => []
  | .drop _ _ _ _ _ => []
  | .atMove _ _ _ _ _ _ => []
  | .byKey _ _ _ => []
  | .forEach _ _ => []

def EStmt.eraseAll : List EStmt → List Stmt
  | [] => []
  | s :: rest => s.erase ++ EStmt.eraseAll rest
end

mutual
/-- A member of an expanded body as the checker sees it: field edits and
edits of lists that are not owned vanish (§7.12.5). -/
def RStmt.erase : RStmt → List Stmt
  | .move d ss t _ => [.move ⟨d, ss, t⟩]
  | .set _ _ => []
  | .append _ _ => []
  | .remove _ _ => []
  | .add l _ => [.append l]
  | .drop l _ _ _ _ => [.remove l]
  | .atMove l _ d ss t _ => [.line l d ss t]
  | .atSet l _ _ _ => [.touch l]
  | .forEach l body => [.forEach l (EStmt.eraseAll body)]
  | .atE l _ _ => [.touch l]
  | .ite c thn els => [.ite c (RStmt.eraseAll thn) (RStmt.eraseAll els)]
  | .fail name _ => [.fail name]

def RStmt.eraseAll : List RStmt → List Stmt
  | [] => []
  | s :: rest => s.erase ++ RStmt.eraseAll rest
end

/-- An expanded action as one Core action: its guards joined. -/
def RAction.erase (a : RAction) : LAction :=
  { name := a.name, delete := a.delete,
    guard := a.guards.foldr .and (.lit true),
    body := RStmt.eraseAll a.body }

/-- The aggregate the checker explores for the run form `r`: its public
actions as their expansions, and the invariants as written. -/
def RAggregate.erase (r : RAggregate) (invariants : List (Name × LExpr)) : LAggregate :=
  { name := r.name, dims := r.dims,
    lists := r.lists.map fun (_, e) => e.dims.map (·.states.length),
    lineStarts := r.lists.map fun (_, e) => e.starts,
    creates := r.creates.map fun c => { name := c.name, start := c.start.map (·.1) },
    actions := r.actions.map (·.erase),
    invariants }

/-- The states of a list of dimensions. -/
def tagsOf (dims : List DimVal) : List Nat := dims.map (·.1)

/-- The states of an entity. -/
def Value.tags (v : Value) : List Nat := tagsOf v.toEnt.dims

/-- An aggregate without its data. -/
def tagState (r : RAggregate) (a : AggVal) : TState :=
  { tags := tagsOf a.dims, lists := fun l => (r.entities a l).map Value.tags }

/-! ## A failed member keeps nothing (§12.2, §7.15) -/

theorem runSteps_failed (program : List RAggregate) :
    ∀ (steps : List Step) (number : Nat) (store : Store) (trace : List (Nat × Traced)),
      (runSteps program steps number store trace).failure.isSome = true →
      (runSteps program steps number store trace).aggregates = []
  | [], _, _, _, h => by simp [runSteps] at h
  | step :: rest, number, store, trace, h => by
    simp only [runSteps] at h ⊢
    split
    · rfl
    · next next entry heq =>
      rw [heq] at h
      exact runSteps_failed program rest _ _ _ h

/-- `fail_unchanged`, for a command: when a member fails, the run ends there
with that failure and no aggregate is kept, whatever the earlier members
did (all or nothing, §12.2). -/
theorem fail_unchanged (program : List RAggregate) (command : Command)
    (h : (run program command).failure.isSome = true) :
    (run program command).aggregates = [] :=
  runSteps_failed program _ _ _ _ h

/-- `fail_unchanged`, for one member: an action that fails gives its
failure and no store, so nothing it built is ever seen (§7.15). -/
theorem fail_unchanged_step (program : List RAggregate) (store : Store) (rest : List Step)
    (number : Nat) (trace : List (Nat × Traced)) (target aggregate action : Nat)
    (args : List Value) (a : AggVal) (f : Failure)
    (ha : store.lets.getD target none = some a)
    (hf : exec (program.getD aggregate {}) ((program.getD aggregate {}).actions.getD action {})
      a args = .error f) :
    runSteps program (.call target aggregate action args :: rest) number store trace =
      { failure := some (number, f), trace := trace.reverse, aggregates := [] } := by
  simp only [runSteps, runStep, ha, hf]

/-! ## Reading and writing the erased state -/

theorem stateOf_eq (dims : List DimVal) (d : Nat) : stateOf dims d = (tagsOf dims).getD d 0 := by
  simp only [stateOf, tagsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases dims[d]? <;> rfl

theorem tagsOf_setDim (dims : List DimVal) (decl : List Dimension) (old : List DimVal)
    (args : List Value) (pick : Nat → Nat → Value) (d t : Nat) (fill : List Fill) :
    tagsOf (setDim dims decl old args pick d t fill) = (tagsOf dims).set d t := by
  simp [tagsOf, setDim, List.map_set]

theorem getD_map_tags (items : List Value) (i : Nat) :
    (items.map Value.tags).getD i [] = (items.getD i .none).tags := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases items[i]? <;> rfl

theorem tags_toValue (e : Ent) : e.toValue.tags = tagsOf e.dims := rfl

/-- What the front end guarantees about the run form of one aggregate: the
owned lists are different fields. -/
def RAggregate.Ok (r : RAggregate) : Prop :=
  ∀ (l l' : Nat) (x x' : Nat × REntity), r.lists[l]? = some x → r.lists[l']? = some x' →
    x.1 = x'.1 → l = l'

/-- Every owned list is a field the aggregate has. -/
def FieldsIn (r : RAggregate) (a : AggVal) : Prop :=
  ∀ (l : Nat) (x : Nat × REntity), r.lists[l]? = some x → x.1 < a.fields.length

/-- A field that is not an owned list. -/
def RAggregate.Plain (r : RAggregate) (f : Nat) : Prop :=
  ∀ (l : Nat) (x : Nat × REntity), r.lists[l]? = some x → x.1 ≠ f

theorem entities_setField (r : RAggregate) (a : AggVal) (f : Nat) (v : Value) (hf : r.Plain f)
    (l : Nat) : r.entities { a with fields := a.fields.set f v } l = r.entities a l := by
  unfold RAggregate.entities
  cases h : r.lists[l]? with
  | none => rfl
  | some x =>
    have := hf l x h
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm this)]

theorem tagState_setField (r : RAggregate) (a : AggVal) (f : Nat) (v : Value) (hf : r.Plain f) :
    tagState r { a with fields := a.fields.set f v } = tagState r a := by
  simp only [tagState, entities_setField r a f v hf]

theorem entities_setDims (r : RAggregate) (a : AggVal) (dims : List DimVal) (l : Nat) :
    r.entities { a with dims := dims } l = r.entities a l := rfl

theorem entities_setList (r : RAggregate) (hr : r.Ok) (a : AggVal) (hin : FieldsIn r a)
    (l : Nat) (x : Nat × REntity) (hl : r.lists[l]? = some x) (items : List Value) (k : Nat) :
    r.entities (r.setList a l items) k = if k = l then items else r.entities a k := by
  unfold RAggregate.entities RAggregate.setList
  rw [hl]
  by_cases hk : k = l
  · subst hk
    have := hin k x hl
    simp [hl, List.getD_eq_getElem?_getD, List.getElem?_set_self this, Value.items]
  · simp only [hk, if_false]
    cases h : r.lists[k]? with
    | none => rfl
    | some y =>
      have hne : x.1 ≠ y.1 := fun e => hk (hr k l y x h hl e.symm)
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem tagState_setList (r : RAggregate) (hr : r.Ok) (a : AggVal) (hin : FieldsIn r a)
    (l : Nat) (x : Nat × REntity) (hl : r.lists[l]? = some x) (items : List Value) :
    tagState r (r.setList a l items) = (tagState r a).setList l (items.map Value.tags) := by
  have hd : (r.setList a l items).dims = a.dims := by
    unfold RAggregate.setList; rw [hl]
  simp only [tagState, TState.setList, hd, entities_setList r hr a hin l x hl]
  congr 1
  funext k
  by_cases hk : k = l <;> simp [hk]

theorem fieldsIn_setList (r : RAggregate) (a : AggVal) (hin : FieldsIn r a) (l : Nat)
    (items : List Value) : FieldsIn r (r.setList a l items) := by
  intro k x hk
  unfold RAggregate.setList
  cases h : r.lists[l]? with
  | none => exact hin k x hk
  | some y => simpa using hin k x hk

theorem TState.setList_self (c : TState) (l : Nat) : c.setList l (c.lists l) = c := by
  cases c with
  | mk tags lists =>
    simp only [TState.setList]
    congr 1
    funext k
    by_cases hk : k = l <;> simp [hk]

/-- An expression reads the same on the aggregate and on its tag state. -/
theorem evalOn_eq (r : RAggregate) (a : AggVal) (entity : Option (List DimVal)) :
    ∀ x : LExpr, evalOn r a entity x = x.evalT (tagState r a) (entity.map tagsOf)
  | .is d ss => by simp [evalOn, LExpr.evalT, stateOf_eq, tagState]
  | .not e => by simp [evalOn, LExpr.evalT, evalOn_eq r a entity e]
  | .and x y => by simp [evalOn, LExpr.evalT, evalOn_eq r a entity x, evalOn_eq r a entity y]
  | .or x y => by simp [evalOn, LExpr.evalT, evalOn_eq r a entity x, evalOn_eq r a entity y]
  | .lit b => rfl
  | .all l d ss => by
    simp [evalOn, LExpr.evalT, tagState, List.all_map, stateOf_eq, Value.tags, Function.comp_def]
  | .any l d ss => by
    simp [evalOn, LExpr.evalT, tagState, List.any_map, stateOf_eq, Value.tags, Function.comp_def]
  | .each l p => by
    simp [evalOn, LExpr.evalT, tagState, List.all_map, Value.tags, tagsOf, Function.comp_def]
  | .line d ss => by
    cases entity <;> simp [evalOn, LExpr.evalT, stateOf_eq]
  | .sub _ _ _ _ => rfl
  | .data _ _ => rfl

theorem findIdx_lt {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat), findIdx p xs = some i → i < xs.length
  | [], _, h => by simp [findIdx] at h
  | x :: xs, i, h => by
    simp only [findIdx] at h
    split at h
    · cases h; simp
    · cases hr : findIdx p xs with
      | none => simp [hr] at h
      | some j =>
        simp [hr] at h
        have := findIdx_lt p xs j hr
        simp; omega

theorem map_eraseIdx' {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat), (xs.eraseIdx i).map f = (xs.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, i + 1 => by simp [List.eraseIdx, map_eraseIdx' f xs i]

theorem TBody.append {t : TState} {pick : Nat → Nat} {dims : Nat → List (List Nat)} :
    ∀ {xs ys : List Stmt} {c c' c'' : TState},
      TBody t pick dims xs c c' → TBody t pick dims ys c' c'' → TBody t pick dims (xs ++ ys) c c''
  | [], _, _, _, _, h1, h2 => by cases h1; exact h2
  | x :: xs, _, _, _, _, h1, h2 => by
    cases h1 with
    | cons _ _ _ mid _ hs hrest => exact .cons x _ _ mid _ hs (TBody.append hrest h2)

theorem TBody.one {t : TState} {pick : Nat → Nat} {dims : Nat → List (List Nat)} {s : Stmt} {c c' : TState}
    (h : TStmt t pick dims s c c') : TBody t pick dims [s] c c' :=
  .cons s [] c c' c' h (.nil c')

/-! ## `for each`: one entity, then the list -/

theorem eachBody_append (t : TState) (before : List Nat) (o : LExpr → Bool) :
    ∀ (xs ys : List Stmt) (cur : List Nat),
      eachBody t before o (xs ++ ys) cur = (eachBody t before o xs cur).bind (eachBody t before o ys)
  | [], _, _ => rfl
  | x :: xs, ys, cur => by
    simp only [List.cons_append, eachBody]
    cases eachStmt t before o x cur with
    | none => rfl
    | some next => exact eachBody_append t before o xs ys next

/-- The oracle of each entity of a list: how its own lists answer a
condition on them, and its data a condition on data (`atomOf`). -/
def atomsOf (r : RAggregate) (a : AggVal) (args : List Value) (ent : REntity) :
    List Value → Nat → LExpr → Bool
  | [], _ => fun _ => false
  | v :: _, 0 => atomOf r a args ent v.toEnt
  | _ :: rest, i + 1 => atomsOf r a args ent rest i

/-- The field of the entity `ent` that a change of one of its own lists
writes (§7.14.10). -/
def EStmt.listField (ent : REntity) : EStmt → Option Nat
  | .add l _ => some (ent.list l).1
  | .drop l _ _ _ _ => some (ent.list l).1
  | .atMove l _ _ _ _ _ => some (ent.list l).1
  | .byKey l _ _ => some (ent.list l).1
  | .forEach l _ => some (ent.list l).1
  | _ => none

/-- A change of an entity's own lists sets that list field and nothing
else. -/
theorem execE_lists (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) (s : EStmt) (f : Nat) (hs : s.listField ent = some f) (cur cur' : Ent)
    (h : execE r ent a args before s cur = .ok cur') : ∃ items, cur' = cur.setItems f items := by
  cases s with
  | add l p =>
    simp only [EStmt.listField, Option.some.injEq] at hs; subst hs
    simp only [execE] at h
    split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  | drop l k g del rules =>
    simp only [EStmt.listField, Option.some.injEq] at hs; subst hs
    simp only [execE] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
  | atMove l k d ss t fill =>
    simp only [EStmt.listField, Option.some.injEq] at hs; subst hs
    simp only [execE] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
  | byKey l k c =>
    simp only [EStmt.listField, Option.some.injEq] at hs; subst hs
    simp only [execE] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨_, rfl⟩
  | forEach l body =>
    simp only [EStmt.listField, Option.some.injEq] at hs; subst hs
    simp only [execE] at h
    split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  | _ => simp [EStmt.listField] at hs

mutual
theorem execE_tags (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) :
    ∀ (s : EStmt) (cur cur' : Ent), execE r ent a args before s cur = .ok cur' →
      eachBody (tagState r a) (tagsOf before.dims) (atomOf r a args ent before) s.erase (tagsOf cur.dims) =
        some (tagsOf cur'.dims)
  | .move d ss t fill, cur, cur', h => by
    simp only [execE] at h
    simp only [EStmt.erase, eachBody, eachStmt, ← stateOf_eq]
    split at h
    · next hc =>
      have hc' : stateOf before.dims d ∈ ss := by simpa using hc
      cases h; simp [hc', tagsOf_setDim]
    · next hc =>
      have hc' : ¬ stateOf before.dims d ∈ ss := by simpa using hc
      cases h; simp [hc']
  | .set f v, cur, cur', h => by
    simp only [execE] at h; cases h; simp [EStmt.erase, eachBody]
  | .setEach f _l p, cur, cur', h => by
    simp only [execE] at h; cases h; simp [EStmt.erase, eachBody]
  | .ite c thn els, cur, cur', h => by
    simp only [execE] at h
    have hc := evalOn_eq r a (some before.dims) (c.fill (atomOf r a args ent before))
    simp only [Option.map_some] at hc
    simp only [EStmt.erase, eachBody, eachStmt, ← hc]
    split at h
    · next hb => simp [hb, execEs_tags r ent a args before thn cur cur' h]
    · next hb => simp [hb, execEs_tags r ent a args before els cur cur' h]
  | .fail _ _, _, _, h => by simp [execE] at h
  | .add l _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [EStmt.erase, eachBody, Ent.setItems]
  | .drop l _ _ _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [EStmt.erase, eachBody, Ent.setItems]
  | .atMove l _ _ _ _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [EStmt.erase, eachBody, Ent.setItems]
  | .byKey l _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [EStmt.erase, eachBody, Ent.setItems]
  | .forEach l _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [EStmt.erase, eachBody, Ent.setItems]

theorem execEs_tags (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) :
    ∀ (body : List EStmt) (cur cur' : Ent), execEs r ent a args before body cur = .ok cur' →
      eachBody (tagState r a) (tagsOf before.dims) (atomOf r a args ent before) (EStmt.eraseAll body) (tagsOf cur.dims) =
        some (tagsOf cur'.dims)
  | [], cur, cur', h => by simp only [execEs] at h; cases h; rfl
  | s :: rest, cur, cur', h => by
    simp only [execEs] at h
    split at h
    · next mid hm =>
      simp only [EStmt.eraseAll, eachBody_append, execE_tags r ent a args before s cur mid hm,
        Option.bind_some]
      exact execEs_tags r ent a args before rest mid cur' h
    · cases h
end

theorem eachEntity_tags (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (body : List EStmt) :
    ∀ (items items' : List Value), eachEntity r ent a args body items = .ok items' →
      eachAll (tagState r a) (EStmt.eraseAll body) (atomsOf r a args ent items) (items.map Value.tags) =
        some (items'.map Value.tags)
  | [], items', h => by simp only [eachEntity] at h; cases h; rfl
  | v :: rest, items', h => by
    simp only [eachEntity] at h
    split at h
    · cases h
    · next e he =>
      split at h
      · cases h
      · next done hd =>
        cases h
        have h1 : eachBody (tagState r a) v.tags (atomOf r a args ent v.toEnt) (EStmt.eraseAll body) v.tags =
            some e.toValue.tags := execEs_tags r ent a args v.toEnt body v.toEnt e he
        have h2 := eachEntity_tags r ent a args body rest done hd
        have h0 : atomsOf r a args ent (v :: rest) 0 = atomOf r a args ent v.toEnt := rfl
        have hs : (fun i => atomsOf r a args ent (v :: rest) (i + 1)) = atomsOf r a args ent rest := rfl
        simp only [List.map_cons, eachAll, h0, hs, h1, h2]

/-! ## What the front end guarantees about a body -/

mutual
/-- No member sets the key field (reserved, §7.14.3); an owned list of an
entity is never its key. -/
def EStmt.keepsKey (key : Nat) (ent : REntity) : EStmt → Bool
  | .set f _ => f != key
  | .setEach f _l _ => f != key
  | .ite _ thn els => EStmt.allKeepKey key ent thn && EStmt.allKeepKey key ent els
  | .add l _ => (ent.list l).1 != key
  | .drop l _ _ _ _ => (ent.list l).1 != key
  | .atMove l _ _ _ _ _ => (ent.list l).1 != key
  | .byKey l _ _ => (ent.list l).1 != key
  | .forEach l _ => (ent.list l).1 != key
  | _ => true

def EStmt.allKeepKey (key : Nat) (ent : REntity) : List EStmt → Bool
  | [] => true
  | s :: rest => s.keepsKey key ent && EStmt.allKeepKey key ent rest
end

mutual
/-- `set`, `append` and `remove` name fields that are not owned lists
(§7.14.3: replacing an owned list is reserved); `add` and `for each` name
owned lists; an appended entity is new: it is in a start state of every
dimension (§7.1, §7.14.3, §7.16.3); nothing sets an entity's key (reserved,
§7.14.3). -/
def RStmt.Ok (r : RAggregate) (args : List Value) : RStmt → Prop
  | .set f _ => r.Plain f
  | .append f _ => r.Plain f
  | .remove f _ => r.Plain f
  | .add l p => (∃ x, r.lists[l]? = some x) ∧
      (arg args p).tags ∈ tuples (r.entity l).starts
  | .atSet l _ f _ => f ≠ (r.entity l).key
  | .forEach l body => (∃ x, r.lists[l]? = some x) ∧
      EStmt.allKeepKey (r.entity l).key (r.entity l) body = true
  | .atE l _ c => (∃ f, c.listField (r.entity l) = some f) ∧
      c.keepsKey (r.entity l).key (r.entity l) = true
  | .ite _ thn els => RStmt.AllOk r args thn ∧ RStmt.AllOk r args els
  | _ => True

def RStmt.AllOk (r : RAggregate) (args : List Value) : List RStmt → Prop
  | [] => True
  | s :: rest => s.Ok r args ∧ RStmt.AllOk r args rest
end

mutual
/-- `E0234`: along the branch path that `a` takes, all members by key of
list `l` use the parameter `key l`. -/
def RStmt.KeyIs (r : RAggregate) (a : AggVal) (key : Nat → Nat) : RStmt → Prop
  | .atMove l k _ _ _ _ => k = key l
  | .atSet l k _ _ => k = key l
  | .atE l k _ => k = key l
  | .ite c thn els =>
    if evalOn r a none c = true then RStmt.AllKeyIs r a key thn else RStmt.AllKeyIs r a key els
  | _ => True

def RStmt.AllKeyIs (r : RAggregate) (a : AggVal) (key : Nat → Nat) : List RStmt → Prop
  | [] => True
  | s :: rest => s.KeyIs r a key ∧ RStmt.AllKeyIs r a key rest
end

/-- The position of the entity that the members by key of list `l` address. -/
def pickOf (r : RAggregate) (a : AggVal) (args : List Value) (key : Nat → Nat) : Nat → Nat :=
  fun l => (findKey (r.entity l) (r.entities a l) (arg args (key l))).getD 0

/-- The entities a new entity of list `l` may be: a start state per dimension. -/
def dimsOf (r : RAggregate) : Nat → List (List Nat) := fun l => tuples (r.entity l).starts

theorem findKey_in (r : RAggregate) (a : AggVal) (l i : Nat) (k : Value)
    (h : findKey (r.entity l) (r.entities a l) k = some i) :
    (∃ x, r.lists[l]? = some x) ∧ i < (r.entities a l).length := by
  refine ⟨?_, findIdx_lt _ _ _ h⟩
  cases hl : r.lists[l]? with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have : r.entities a l = [] := by unfold RAggregate.entities; rw [hl]
    rw [this] at h; simp [findKey, findIdx] at h

/-! ## A body on real data is the body as written on tag states -/

theorem fieldsIn_setField (r : RAggregate) (a : AggVal) (hin : FieldsIn r a) (f : Nat)
    (v : Value) : FieldsIn r { a with fields := a.fields.set f v } := by
  intro k x hk
  simpa using hin k x hk

mutual
theorem execS_tags (r : RAggregate) (hr : r.Ok) (a : AggVal) (args : List Value)
    (key : Nat → Nat) :
    ∀ (s : RStmt) (cur cur' : AggVal), s.Ok r args → s.KeyIs r a key → FieldsIn r cur →
      execS r a args s cur = .ok cur' →
      FieldsIn r cur' ∧
        TBody (tagState r a) (pickOf r a args key) (dimsOf r) s.erase
          (tagState r cur) (tagState r cur')
  | .move d ss t fill, cur, cur', _, _, hin, h => by
    simp only [execS] at h
    split at h
    · next hc =>
      cases h
      refine ⟨hin, ?_⟩
      have : tagState r { cur with dims := setDim cur.dims r.dims a.dims args noPick d t fill } =
          (tagState r cur).setTag d t := by
        simp [tagState, TState.setTag, tagsOf_setDim, entities_setDims]
      rw [this]
      exact TBody.one (TStmt.move ⟨d, ss, t⟩ _ (by simpa [stateOf_eq, tagState] using hc))
    · cases h
  | .set f v, cur, cur', hok, _, hin, h => by
    simp only [execS] at h; cases h
    exact ⟨fieldsIn_setField r cur hin f _, by
      rw [tagState_setField r cur f _ hok]; exact .nil _⟩
  | .append f p, cur, cur', hok, _, hin, h => by
    simp only [execS] at h; cases h
    exact ⟨fieldsIn_setField r cur hin f _, by
      rw [tagState_setField r cur f _ hok]; exact .nil _⟩
  | .remove f p, cur, cur', hok, _, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
      exact ⟨fieldsIn_setField r cur hin f _, by
        rw [tagState_setField r cur f _ hok]; exact .nil _⟩
    · cases h; exact ⟨hin, .nil _⟩
  | .add l p, cur, cur', hok, _, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · cases h
      obtain ⟨⟨x, hl⟩, hnew⟩ := hok
      refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
      rw [tagState_setList r hr cur hin l x hl]
      have := TStmt.append (t := tagState r a) (pick := pickOf r a args key) (dims := dimsOf r)
        l _ (tagState r cur) hnew
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact TBody.one this
  | .drop l k g _ _, cur, cur', _, _, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
        obtain ⟨⟨x, hl⟩, hlt⟩ := findKey_in r a l i _ hfind
        refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
        rw [tagState_setList r hr cur hin l x hl]
        have := TStmt.remove (t := tagState r a) (pick := pickOf r a args key) (dims := dimsOf r)
          l i (tagState r cur) (by simpa [tagState] using hlt)
        simp only [map_eraseIdx']
        exact TBody.one this
      · cases h
  | .atMove l k d ss t fill, cur, cur', _, hkey, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · next hc =>
        cases h
        obtain ⟨⟨x, hl⟩, hlt⟩ := findKey_in r a l i _ hfind
        have hpick : pickOf r a args key l = i := by
          have hk : k = key l := hkey
          simp [pickOf, ← hk, hfind]
        refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
        rw [tagState_setList r hr cur hin l x hl]
        have := TStmt.line (t := tagState r a) (pick := pickOf r a args key) (dims := dimsOf r)
          l d ss t (tagState r cur) (by simpa [tagState, hpick] using hlt)
          (by
            rw [hpick]
            show ss.contains ((((r.entities a l).map Value.tags).getD i []).getD d 0) = true
            rw [getD_map_tags, Value.tags, ← stateOf_eq]; exact hc)
        rw [hpick] at this
        have hres : ((r.entities cur l).set i
              (Ent.toValue { ((r.entities cur l).getD i Value.none).toEnt with
                dims := setDim ((r.entities cur l).getD i Value.none).toEnt.dims (r.entity l).dims
                  ((r.entities a l).getD i Value.none).toEnt.dims args noPick d t fill })).map Value.tags =
            ((tagState r cur).lists l).set i ((((tagState r cur).lists l).getD i []).set d t) := by
          show _ = ((r.entities cur l).map Value.tags).set i
            ((((r.entities cur l).map Value.tags).getD i []).set d t)
          rw [List.map_set, getD_map_tags, tags_toValue, tagsOf_setDim]; rfl
        rw [hres]
        exact TBody.one this
      · cases h
  | .atSet l k f v, cur, cur', _, hkey, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      cases h
      obtain ⟨⟨x, hl⟩, hlt⟩ := findKey_in r a l i _ hfind
      have hpick : pickOf r a args key l = i := by
        have hk : k = key l := hkey
        simp [pickOf, ← hk, hfind]
      refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
      rw [tagState_setList r hr cur hin l x hl]
      have hres : ((r.entities cur l).set i
            (Ent.toValue { ((r.entities cur l).getD i Value.none).toEnt with
              fields := ((r.entities cur l).getD i Value.none).toEnt.fields.set f
                (v.eval args (((r.entities a l).getD i Value.none).toEnt.fields.getD f
                  Value.none)) })).map
              Value.tags = (tagState r cur).lists l := by
        show _ = (r.entities cur l).map Value.tags
        rw [List.map_set, tags_toValue]
        by_cases hi : i < (r.entities cur l).length
        · apply List.ext_getElem?
          intro n
          by_cases hn : i = n
          · subst hn
            simp [hi, Value.tags, List.getD_eq_getElem?_getD]
          · simp [List.getElem?_set_ne hn]
        · rw [List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt hi)]
      rw [hres, TState.setList_self]
      exact TBody.one (TStmt.touch l _ (by simpa [tagState, hpick] using hlt))
  | .atE l k c, cur, cur', hok, hkey, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
      · next e' he =>
        cases h
        obtain ⟨⟨f, hf⟩, -⟩ := hok
        obtain ⟨items, rfl⟩ := execE_lists r (r.entity l) a args _ c f hf _ _ he
        obtain ⟨⟨x, hl⟩, hlt⟩ := findKey_in r a l i _ hfind
        have hpick : pickOf r a args key l = i := by
          have hk : k = key l := hkey
          simp [pickOf, ← hk, hfind]
        refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
        rw [tagState_setList r hr cur hin l x hl]
        have hres : ((r.entities cur l).set i
              (Ent.setItems ((r.entities cur l).getD i Value.none).toEnt f items).toValue).map
                Value.tags = (tagState r cur).lists l := by
          show _ = (r.entities cur l).map Value.tags
          rw [List.map_set, tags_toValue]
          by_cases hi : i < (r.entities cur l).length
          · apply List.ext_getElem?
            intro n
            by_cases hn : i = n
            · subst hn
              simp [hi, Value.tags, Ent.setItems, List.getD_eq_getElem?_getD]
            · simp [List.getElem?_set_ne hn]
          · rw [List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt hi)]
        rw [hres, TState.setList_self]
        exact TBody.one (TStmt.touch l _ (by simpa [tagState, hpick] using hlt))
  | .forEach l body, cur, cur', hok, _, hin, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next items hitems =>
      cases h
      obtain ⟨⟨x, hl⟩, -⟩ := hok
      refine ⟨fieldsIn_setList r cur hin l _, ?_⟩
      rw [tagState_setList r hr cur hin l x hl]
      exact TBody.one (TStmt.forEach l _ _ _ _
        (eachEntity_tags r (r.entity l) a args body _ items hitems))
  | .ite c thn els, cur, cur', hok, hkey, hin, h => by
    simp only [execS] at h
    simp only [RStmt.KeyIs] at hkey
    have hc := evalOn_eq r a none c
    simp only [Option.map_none] at hc
    split at h
    · next hb =>
      rw [if_pos hb] at hkey
      obtain ⟨hin', hbody⟩ := execSs_tags r hr a args key thn cur cur' hok.1 hkey hin h
      exact ⟨hin', TBody.one (TStmt.iteThen c _ _ _ _ (by rw [← hc]; exact hb) hbody)⟩
    · next hb =>
      rw [if_neg hb] at hkey
      obtain ⟨hin', hbody⟩ := execSs_tags r hr a args key els cur cur' hok.2 hkey hin h
      exact ⟨hin', TBody.one (TStmt.iteElse c _ _ _ _ (by rw [← hc]; simpa using hb) hbody)⟩
  | .fail _ _, _, _, _, _, _, h => by simp [execS] at h

theorem execSs_tags (r : RAggregate) (hr : r.Ok) (a : AggVal) (args : List Value)
    (key : Nat → Nat) :
    ∀ (body : List RStmt) (cur cur' : AggVal), RStmt.AllOk r args body →
      RStmt.AllKeyIs r a key body → FieldsIn r cur →
      execSs r a args body cur = .ok cur' →
      FieldsIn r cur' ∧
        TBody (tagState r a) (pickOf r a args key) (dimsOf r) (RStmt.eraseAll body)
          (tagState r cur) (tagState r cur')
  | [], cur, cur', _, _, hin, h => by
    simp only [execSs] at h; cases h; exact ⟨hin, .nil _⟩
  | s :: rest, cur, cur', hok, hkey, hin, h => by
    simp only [execSs] at h
    split at h
    · next mid hm =>
      obtain ⟨hin1, h1⟩ := execS_tags r hr a args key s cur mid hok.1 hkey.1 hin hm
      obtain ⟨hin2, h2⟩ := execSs_tags r hr a args key rest mid cur' hok.2 hkey.2 hin1 h
      exact ⟨hin2, TBody.append h1 h2⟩
    · cases h
end

/-! ## Tag states stay well-formed -/

theorem within_set {sizes x : List Nat} {d v : Nat} (h : Within sizes x)
    (hv : ∀ hd : d < sizes.length, v < sizes[d]) : Within sizes (x.set d v) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi hi'
  simp only [List.getElem_set]
  split
  · next heq => subst heq; exact hv hi'
  · exact h.2 i (by simpa using hi) hi'

mutual
theorem eachStmt_within (e : LAggregate) (t : TState) (before sizes : List Nat) (o : LExpr → Bool) :
    ∀ (s : Stmt) (cur cur' : List Nat), eachStmt t before o s cur = some cur' →
      s.WfIn e (some sizes) → Within sizes cur → Within sizes cur'
  | .move m, cur, cur', h, hs, hc => by
    simp only [eachStmt] at h
    simp only [Stmt.WfIn] at hs
    obtain ⟨n, hn, htarget, -⟩ := hs
    split at h
    · cases h
      refine within_set hc ?_
      intro hd
      have : sizes[m.dim]? = some sizes[m.dim] := List.getElem?_eq_getElem hd
      rw [this] at hn; cases hn; exact htarget
    · cases h; exact hc
  | .ite c thn els, cur, cur', h, hs, hc => by
    simp only [eachStmt] at h
    simp only [Stmt.WfIn] at hs
    split at h
    · exact eachBody_within e t before sizes o thn cur cur' h hs.2.1 hc
    · exact eachBody_within e t before sizes o els cur cur' h hs.2.2 hc
  | .fail _, _, _, h, _, _ => by simp [eachStmt] at h
  | .call _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc
  | .line _ _ _ _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc
  | .touch _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc
  | .append _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc
  | .remove _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc
  | .forEach _ _, _, _, h, _, hc => by simp only [eachStmt] at h; cases h; exact hc

theorem eachBody_within (e : LAggregate) (t : TState) (before sizes : List Nat) (o : LExpr → Bool) :
    ∀ (body : List Stmt) (cur cur' : List Nat), eachBody t before o body cur = some cur' →
      Stmt.AllWfIn e (some sizes) body → Within sizes cur → Within sizes cur'
  | [], cur, cur', h, _, hc => by simp only [eachBody] at h; cases h; exact hc
  | s :: rest, cur, cur', h, hs, hc => by
    simp only [eachBody] at h
    simp only [Stmt.AllWfIn] at hs
    split at h
    · next mid hm =>
      exact eachBody_within e t before sizes o rest mid cur' h hs.2
        (eachStmt_within e t before sizes o s cur mid hm hs.1 hc)
    · cases h
end

theorem eachAll_within (e : LAggregate) (t : TState) (sizes : List Nat) (body : List Stmt)
    (hbody : Stmt.AllWfIn e (some sizes) body) :
    ∀ (O : Nat → LExpr → Bool) (items items' : List (List Nat)), eachAll t body O items = some items' →
      (∀ x ∈ items, Within sizes x) → ∀ x ∈ items', Within sizes x
  | _, [], items', h, _ => by simp only [eachAll] at h; cases h; simp
  | O, v :: rest, items', h, hin => by
    simp only [eachAll] at h
    split at h
    · cases h
    · next v' hv =>
      split at h
      · cases h
      · next done hd =>
        cases h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact eachBody_within e t v sizes (O 0) body v _ hv hbody (hin v (by simp))
        · exact eachAll_within e t sizes body hbody _ rest done hd
            (fun y hy => hin y (by simp [hy])) x hx

theorem wf_setList {e : LAggregate} {c : TState} (hc : c.Wf e) (l : Nat) (items : List (List Nat))
    (h : ∀ sizes, e.lists[l]? = some sizes → ∀ x ∈ items, Within sizes x) :
    (c.setList l items).Wf e := by
  refine ⟨hc.1, ?_⟩
  intro k sizes hk x hx
  simp only [TState.setList] at hx
  by_cases hkl : k = l
  · subst hkl; simp only [if_true] at hx; exact h sizes hk x hx
  · simp only [hkl, if_false] at hx; exact hc.2 k sizes hk x hx

mutual
theorem TStmt_wf (e : LAggregate) (hpos : ∀ sizes ∈ e.lists, ∀ n ∈ sizes, 0 < n)
    (t : TState) (ht : t.Wf e) (pick : Nat → Nat) (dims : Nat → List (List Nat))
    (hdims : ∀ l sizes, e.lists[l]? = some sizes → ∀ x ∈ dims l, Within sizes x) :
    ∀ (s : Stmt) (c c' : TState), TStmt t pick dims s c c' → s.WfIn e none → c.Wf e → c'.Wf e
  | .move m, c, c', h, hs, hc => by
    cases h
    simp only [Stmt.WfIn, Move.WfIn] at hs
    obtain ⟨hd, htarget, -⟩ := hs
    exact ⟨within_set hc.1 (fun _ => by simpa using htarget), hc.2⟩
  | .line l d ss target, c, c', h, hs, hc => by
    cases h
    simp only [Stmt.WfIn] at hs
    obtain ⟨sizes, hsizes, n, hn, htarget, -⟩ := hs
    refine wf_setList hc l _ ?_
    intro sizes' hl x hx
    have hsz : sizes' = sizes := by
      have : e.lists[l]? = some sizes := hsizes
      rw [this] at hl; cases hl; rfl
    subst hsz
    by_cases hp : pick l < (c.lists l).length
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hc.2 l sizes' hl x hx
      · refine within_set ?_ (fun hd => by
          have : sizes'[d]? = some sizes'[d] := List.getElem?_eq_getElem hd
          have hn' : sizes'[d]? = some n := hn
          rw [this] at hn'; cases hn'; exact htarget)
        apply hc.2 l sizes' hl
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hp)] at hx
      exact hc.2 l sizes' hl x hx
  | .touch _, c, c', h, _, hc => by cases h; exact hc
  | .append l, c, c', h, hs, hc => by
    cases h with
    | append _ y _ hy =>
    refine wf_setList hc l _ ?_
    intro sizes hl x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ht.2 l sizes hl x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hdims l sizes hl _ hy
  | .remove l, c, c', h, _, hc => by
    cases h
    refine wf_setList hc l _ ?_
    intro sizes hl x hx
    exact ht.2 l sizes hl x ((List.eraseIdx_sublist _ _).subset hx)
  | .forEach l body, c, c', h, hs, hc => by
    cases h with
    | forEach _ _ O items _ hitems =>
      simp only [Stmt.WfIn] at hs
      obtain ⟨sizes, hsizes, hbody⟩ := hs
      refine wf_setList hc l _ ?_
      intro sizes' hl
      have hsz : sizes' = sizes := by
        have : e.lists[l]? = some sizes := hsizes
        rw [this] at hl; cases hl; rfl
      subst hsz
      exact eachAll_within e t sizes' body hbody O _ items hitems (ht.2 l sizes' hl)
  | .ite cond thn els, c, c', h, hs, hc => by
    simp only [Stmt.WfIn] at hs
    cases h with
    | iteThen _ _ _ _ _ _ hb => exact TBody_wf e hpos t ht pick dims hdims thn c c' hb hs.2.1 hc
    | iteElse _ _ _ _ _ _ hb => exact TBody_wf e hpos t ht pick dims hdims els c c' hb hs.2.2 hc
  | .call _, _, _, h, _, _ => by cases h
  | .fail _, _, _, h, _, _ => by cases h

theorem TBody_wf (e : LAggregate) (hpos : ∀ sizes ∈ e.lists, ∀ n ∈ sizes, 0 < n)
    (t : TState) (ht : t.Wf e) (pick : Nat → Nat) (dims : Nat → List (List Nat))
    (hdims : ∀ l sizes, e.lists[l]? = some sizes → ∀ x ∈ dims l, Within sizes x) :
    ∀ (body : List Stmt) (c c' : TState), TBody t pick dims body c c' →
      Stmt.AllWfIn e none body → c.Wf e → c'.Wf e
  | [], c, c', h, _, hc => by cases h; exact hc
  | s :: rest, c, c', h, hs, hc => by
    simp only [Stmt.AllWfIn] at hs
    cases h with
    | cons _ _ _ mid _ h1 h2 =>
      exact TBody_wf e hpos t ht pick dims hdims rest mid c' h2 hs.2
        (TStmt_wf e hpos t ht pick dims hdims s c mid h1 hs.1 hc)
end

/-! ## A whole action -/

theorem guardsHold_eq (r : RAggregate) (a : AggVal) :
    ∀ guards : List LExpr,
      guardsHold r a guards = (guards.foldr LExpr.and (.lit true)).evalT (tagState r a) none
  | [] => rfl
  | g :: rest => by
    have ih := guardsHold_eq r a rest
    have hg := evalOn_eq r a none g
    simp only [guardsHold, List.all_cons, List.foldr_cons, LExpr.evalT, Option.map_none] at ih hg ⊢
    rw [ih, hg]

/-- What the front end guarantees about running `act` on `a` with `args`
(`RStmt.Ok`, and `E0234` on the branch path that `a` takes). -/
structure RunOk (r : RAggregate) (act : RAction) (a : AggVal) (args : List Value) : Prop where
  body : RStmt.AllOk r args act.body
  keys : ∃ key, RStmt.AllKeyIs r a key act.body

theorem finish_ok (r : RAggregate) (x y : AggVal) (h : finish r x = .ok (some y)) :
    y = x ∧ clash r x = none := by
  unfold finish at h
  split at h
  · cases h
  · next hc =>
    split at h
    · cases h
    · cases h; exact ⟨rfl, hc⟩

/-- `exec_tags`: a successful run of an action on real data is a run of the
action as the checker sees it (data erased) on the tag states. -/
theorem exec_tags (r : RAggregate) (hr : r.Ok) (act : RAction) (a a' : AggVal)
    (args : List Value) (hok : RunOk r act a args) (hin : FieldsIn r a)
    (h : exec r act a args = .ok (some a')) :
    FieldsIn r a' ∧ TStep (dimsOf r) act.erase (tagState r a) (tagState r a') := by
  unfold exec at h
  split at h
  · next hg =>
    split at h
    · cases h
    · split at h
      · next result hres =>
        obtain ⟨rfl, -⟩ := finish_ok r result a' h
        obtain ⟨key, hkey⟩ := hok.keys
        obtain ⟨hin', hb⟩ := execSs_tags r hr a args key act.body a a' hok.body hkey hin hres
        exact ⟨hin', by rw [← hg, guardsHold_eq]; rfl, pickOf r a args key, hb⟩
      · cases h
  · cases h

theorem exec_change (r : RAggregate) (act : RAction) (a a' : AggVal) (args : List Value)
    (h : exec r act a args = .ok (some a')) : act.delete = false := by
  unfold exec at h
  split at h
  · split at h
    · cases h
    · next hd => simpa using hd
  · cases h

/-! ## Keys stay distinct -/

/-- The keys of the entities of a list. -/
def keysOf (key : Nat) (items : List Value) : List Value :=
  items.map fun v => v.toEnt.fields.getD key .none

/-- No two keys are equal (§7.14.1, §12.3.1). -/
def Distinct (keys : List Value) : Prop := keys.Pairwise fun x y => x.eq y = false

theorem findIdx_none {α : Type} (p : α → Bool) :
    ∀ xs : List α, findIdx p xs = none → ∀ x ∈ xs, p x = false
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    simp only [findIdx] at h
    split at h
    · cases h
    · next hy =>
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hy
      · cases hr : findIdx p ys with
        | none => exact findIdx_none p ys hr x hx
        | some j => simp [hr] at h

theorem map_set_same {α β : Type} (f : α → β) (d : α) (xs : List α) (i : Nat) (v : α)
    (h : f v = f (xs.getD i d)) : (xs.set i v).map f = xs.map f := by
  by_cases hi : i < xs.length
  · apply List.ext_getElem?
    intro n
    by_cases hn : i = n
    · subst hn
      simp [hi, h, List.getD_eq_getElem?_getD]
    · simp [List.getElem?_set_ne hn]
  · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hi)]

mutual
theorem execE_key (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) (key : Nat) :
    ∀ (s : EStmt) (cur cur' : Ent), s.keepsKey key ent = true →
      execE r ent a args before s cur = .ok cur' →
      cur'.fields.getD key .none = cur.fields.getD key .none
  | .move d ss t fill, cur, cur', _, h => by
    simp only [execE] at h
    split at h <;> (cases h; rfl)
  | .set f v, cur, cur', hk, h => by
    simp only [execE] at h; cases h
    have : f ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne this]
  | .setEach f _l p, cur, cur', hk, h => by
    simp only [execE] at h; cases h
    have : f ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne this]
  | .ite c thn els, cur, cur', hk, h => by
    simp only [execE] at h
    simp only [EStmt.keepsKey, Bool.and_eq_true] at hk
    split at h
    · exact execEs_key r ent a args before key thn cur cur' hk.1 h
    · exact execEs_key r ent a args before key els cur cur' hk.2 h
  | .fail _ _, _, _, _, h => by simp [execE] at h
  | .add l _, cur, cur', hk, h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    have hne : (ent.list l).1 ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [Ent.setItems, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  | .drop l _ _ _ _, cur, cur', hk, h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    have hne : (ent.list l).1 ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [Ent.setItems, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  | .atMove l _ _ _ _ _, cur, cur', hk, h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    have hne : (ent.list l).1 ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [Ent.setItems, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  | .byKey l _ _, cur, cur', hk, h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    have hne : (ent.list l).1 ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [Ent.setItems, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  | .forEach l _, cur, cur', hk, h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    have hne : (ent.list l).1 ≠ key := by simpa [EStmt.keepsKey] using hk
    simp [Ent.setItems, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem execEs_key (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) (key : Nat) :
    ∀ (body : List EStmt) (cur cur' : Ent), EStmt.allKeepKey key ent body = true →
      execEs r ent a args before body cur = .ok cur' →
      cur'.fields.getD key .none = cur.fields.getD key .none
  | [], cur, cur', _, h => by simp only [execEs] at h; cases h; rfl
  | s :: rest, cur, cur', hk, h => by
    simp only [execEs] at h
    simp only [EStmt.allKeepKey, Bool.and_eq_true] at hk
    split at h
    · next mid hm =>
      rw [execEs_key r ent a args before key rest mid cur' hk.2 h,
        execE_key r ent a args before key s cur mid hk.1 hm]
    · cases h
end

theorem eachEntity_keys (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (key : Nat) (body : List EStmt) (hk : EStmt.allKeepKey key ent body = true) :
    ∀ (items items' : List Value), eachEntity r ent a args body items = .ok items' →
      keysOf key items' = keysOf key items
  | [], items', h => by simp only [eachEntity] at h; cases h; rfl
  | v :: rest, items', h => by
    simp only [eachEntity] at h
    split at h
    · cases h
    · next e he =>
      split at h
      · cases h
      · next done hd =>
        cases h
        have h1 := execEs_key r ent a args v.toEnt key body v.toEnt e hk he
        have h2 := eachEntity_keys r ent a args key body hk rest done hd
        simp only [keysOf, List.map_cons] at h2 ⊢
        rw [h2]
        congr 1

/-- The keys of every owned list of `a` are distinct. -/
def KeysOk (r : RAggregate) (a : AggVal) : Prop :=
  ∀ (l : Nat) (x : Nat × REntity), r.lists[l]? = some x →
    Distinct (keysOf x.2.key (r.entities a l))

theorem entity_eq (r : RAggregate) (l : Nat) (x : Nat × REntity) (hl : r.lists[l]? = some x) :
    r.entity l = x.2 := by
  simp [RAggregate.entity, List.getD_eq_getElem?_getD, hl]

theorem keysOk_setList (r : RAggregate) (hr : r.Ok) (cur : AggVal) (hin : FieldsIn r cur)
    (hcur : KeysOk r cur) (l : Nat) (x : Nat × REntity) (hl : r.lists[l]? = some x)
    (items : List Value) (h : Distinct (keysOf x.2.key items)) :
    KeysOk r (r.setList cur l items) := by
  intro k y hk
  rw [entities_setList r hr cur hin l x hl]
  by_cases hkl : k = l
  · subst hkl
    rw [hl] at hk; cases hk
    simpa using h
  · simpa [hkl] using hcur k y hk

mutual
theorem execS_keys (r : RAggregate) (hr : r.Ok) (a : AggVal) (ha : KeysOk r a)
    (args : List Value) :
    ∀ (s : RStmt) (cur cur' : AggVal), s.Ok r args → FieldsIn r cur → KeysOk r cur →
      execS r a args s cur = .ok cur' → FieldsIn r cur' ∧ KeysOk r cur'
  | .move d ss t fill, cur, cur', _, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h; exact ⟨hin, hk⟩
    · cases h
  | .set f v, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h; cases h
    exact ⟨fieldsIn_setField r cur hin f _, fun l x hl => by
      rw [entities_setField r cur f _ hok]; exact hk l x hl⟩
  | .append f p, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h; cases h
    exact ⟨fieldsIn_setField r cur hin f _, fun l x hl => by
      rw [entities_setField r cur f _ hok]; exact hk l x hl⟩
  | .remove f p, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
      exact ⟨fieldsIn_setField r cur hin f _, fun l x hl => by
        rw [entities_setField r cur f _ hok]; exact hk l x hl⟩
    · cases h; exact ⟨hin, hk⟩
  | .add l p, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next hfind =>
      cases h
      obtain ⟨⟨x, hl⟩, -⟩ := hok
      refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
      rw [entity_eq r l x hl] at hfind
      have hnone := findIdx_none _ _ hfind
      simp only [keysOf, List.map_append, List.map_cons, List.map_nil, Distinct]
      refine List.pairwise_append.2 ⟨ha l x hl, List.pairwise_singleton _ _, ?_⟩
      intro u hu w hw
      simp only [List.mem_singleton] at hw
      subst hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact hnone v hv
  | .drop l k g _ _, cur, cur', _, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
        obtain ⟨⟨x, hl⟩, -⟩ := findKey_in r a l i _ hfind
        refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
        simp only [keysOf, map_eraseIdx', Distinct]
        exact (ha l x hl).sublist (List.eraseIdx_sublist _ _)
      · cases h
  | .atMove l k d ss t fill, cur, cur', _, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
        obtain ⟨⟨x, hl⟩, -⟩ := findKey_in r a l i _ hfind
        refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
        have same : ∀ v : Value, v.toEnt.fields.getD x.2.key Value.none =
            ((r.entities cur l).getD i Value.none).toEnt.fields.getD x.2.key Value.none →
            Distinct (keysOf x.2.key ((r.entities cur l).set i v)) := fun v hv => by
          simp only [keysOf]
          rw [map_set_same (fun v => v.toEnt.fields.getD x.2.key Value.none) Value.none
            (r.entities cur l) i v hv]
          exact hk l x hl
        exact same _ rfl
      · cases h
  | .atSet l k f v, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      cases h
      obtain ⟨⟨x, hl⟩, -⟩ := findKey_in r a l i _ hfind
      refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
      have hne : f ≠ x.2.key := by rw [← entity_eq r l x hl]; exact hok
      have same : ∀ v : Value, v.toEnt.fields.getD x.2.key Value.none =
          ((r.entities cur l).getD i Value.none).toEnt.fields.getD x.2.key Value.none →
          Distinct (keysOf x.2.key ((r.entities cur l).set i v)) := fun v hv => by
        simp only [keysOf]
        rw [map_set_same (fun v => v.toEnt.fields.getD x.2.key Value.none) Value.none
          (r.entities cur l) i v hv]
        exact hk l x hl
      exact same _ (by
        simp [Ent.toValue, Value.toEnt, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne])
  | .atE l k c, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
      · next e' he =>
        cases h
        obtain ⟨-, hkeep⟩ := hok
        obtain ⟨⟨x, hl⟩, -⟩ := findKey_in r a l i _ hfind
        have hsame := execE_key r (r.entity l) a args _ (r.entity l).key c _ e' hkeep he
        rw [entity_eq r l x hl] at hsame
        refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
        have same : ∀ v : Value, v.toEnt.fields.getD x.2.key Value.none =
            ((r.entities cur l).getD i Value.none).toEnt.fields.getD x.2.key Value.none →
            Distinct (keysOf x.2.key ((r.entities cur l).set i v)) := fun v hv => by
          simp only [keysOf]
          rw [map_set_same (fun v => v.toEnt.fields.getD x.2.key Value.none) Value.none
            (r.entities cur l) i v hv]
          exact hk l x hl
        exact same _ (by simpa [Ent.toValue, Value.toEnt] using hsame)
  | .forEach l body, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · cases h
    · next items hitems =>
      cases h
      obtain ⟨⟨x, hl⟩, hkeep⟩ := hok
      refine ⟨fieldsIn_setList r cur hin l _, keysOk_setList r hr cur hin hk l x hl _ ?_⟩
      have hsame := eachEntity_keys r (r.entity l) a args (r.entity l).key body hkeep _ items hitems
      rw [entity_eq r l x hl] at hsame
      rw [hsame]
      exact ha l x hl
  | .ite c thn els, cur, cur', hok, hin, hk, h => by
    simp only [execS] at h
    split at h
    · exact execSs_keys r hr a ha args thn cur cur' hok.1 hin hk h
    · exact execSs_keys r hr a ha args els cur cur' hok.2 hin hk h
  | .fail _ _, _, _, _, _, _, h => by simp [execS] at h

theorem execSs_keys (r : RAggregate) (hr : r.Ok) (a : AggVal) (ha : KeysOk r a)
    (args : List Value) :
    ∀ (body : List RStmt) (cur cur' : AggVal), RStmt.AllOk r args body → FieldsIn r cur →
      KeysOk r cur → execSs r a args body cur = .ok cur' → FieldsIn r cur' ∧ KeysOk r cur'
  | [], cur, cur', _, hin, hk, h => by simp only [execSs] at h; cases h; exact ⟨hin, hk⟩
  | s :: rest, cur, cur', hok, hin, hk, h => by
    simp only [execSs] at h
    split at h
    · next mid hm =>
      obtain ⟨hin1, hk1⟩ := execS_keys r hr a ha args s cur mid hok.1 hin hk hm
      exact execSs_keys r hr a ha args rest mid cur' hok.2 hin1 hk1 h
    · cases h
end

/-! ## The theorems (PLAN.md W1b) -/

/-- No identity is in two owned lists of one entity type (§7.14.1,
2026-12-12): an entity's identity is unique in its aggregate per entity
type, not only within its list. -/
def KeysApart (r : RAggregate) (a : AggVal) : Prop :=
  ∀ l1 l2, l1 < l2 → l2 < r.lists.length → (r.entity l1).name = (r.entity l2).name →
    ∀ u ∈ r.entities a l1, ∀ v ∈ r.entities a l2, (r.keyOf l1 u).eq (r.keyOf l2 v) = false

/-- What `finish` checks is `KeysApart`. -/
theorem clash_none (r : RAggregate) (a : AggVal) (h : clash r a = none) : KeysApart r a := by
  intro l1 l2 h12 h2 hname u hu v hv
  unfold clash at h
  rw [List.findSome?_eq_none_iff] at h
  have h2' := h l2 (List.mem_range.2 h2)
  rw [List.findSome?_eq_none_iff] at h2'
  have h1 := h2' l1 (List.mem_range.2 h12)
  unfold clashIn at h1
  rw [if_pos hname, List.findSome?_eq_none_iff] at h1
  have hv' := h1 v hv
  split at hv'
  · cases hv'
  · next hany =>
    cases hk : (r.keyOf l1 u).eq (r.keyOf l2 v)
    · rfl
    · exact absurd (List.any_eq_true.2 ⟨u, hu, hk⟩) hany

/-- A well-formed aggregate at run time: it has its owned lists, every
state of the aggregate and of its entities is one its declaration has, and
the keys of every owned list are distinct. -/
structure AggVal.Wf (r : RAggregate) (a : AggVal) : Prop where
  fields : FieldsIn r a
  tags : (tagState r a).Wf (r.erase [])
  keys : KeysOk r a
  /-- No identity is in two owned lists of one entity type (§7.14.1). -/
  apart : KeysApart r a

/-- What the front end guarantees about the run form of an aggregate with
its invariants: the owned lists are different fields, every index is in
range (`LAggregate.Wf`), and every action obeys `E0222` (`LAction.Linear`). -/
structure RAggregate.Checked (r : RAggregate) (invariants : List (Name × LExpr)) : Prop where
  lists : r.Ok
  wf : (r.erase invariants).Wf
  linear : ∀ act ∈ r.actions, act.erase.Linear (r.erase invariants)

theorem dimsOf_fun (r : RAggregate) (invs : List (Name × LExpr)) :
    (r.erase invs).startLines = dimsOf r := by
  funext l
  simp only [LAggregate.startLines, RAggregate.erase, dimsOf, RAggregate.entity]
  cases hl : r.lists[l]? with
  | some x => simp [List.getD_eq_getElem?_getD, List.getElem?_map, hl]
  | none => simp [List.getD_eq_getElem?_getD, List.getElem?_map, hl]; rfl

theorem dimsOf_within (r : RAggregate) (invs : List (Name × LExpr)) (hc : r.Checked invs) :
    ∀ l sizes, (r.erase invs).lists[l]? = some sizes → ∀ x ∈ dimsOf r l, Within sizes x := by
  intro l sizes hl x hx
  rw [← dimsOf_fun r invs] at hx
  exact hc.wf.2.2.2.2.2.2 l sizes hl x hx

theorem exec_body (r : RAggregate) (act : RAction) (a a' : AggVal) (args : List Value)
    (h : exec r act a args = .ok (some a')) :
    execSs r a args act.body a = .ok a' ∧ clash r a' = none := by
  unfold exec at h
  split at h
  · split at h
    · cases h
    · split at h
      · next result hres =>
        obtain ⟨rfl, hc⟩ := finish_ok r result a' h
        exact ⟨hres, hc⟩
      · cases h
  · cases h

/-- `exec_preserves_wf`: a successful action turns a well-formed aggregate
into a well-formed aggregate. -/
theorem exec_preserves_wf (r : RAggregate) (invs : List (Name × LExpr)) (hc : r.Checked invs)
    (act : RAction) (hact : act ∈ r.actions) (a a' : AggVal) (args : List Value)
    (hok : RunOk r act a args) (ha : a.Wf r) (h : exec r act a args = .ok (some a')) :
    a'.Wf r := by
  obtain ⟨hin', -, pick, hbody⟩ := exec_tags r hc.lists act a a' args hok ha.fields h
  have hmem : act.erase ∈ (r.erase invs).actions := List.mem_map.2 ⟨act, hact, rfl⟩
  refine ⟨hin', ?_, ?_, ?_⟩
  · exact TBody_wf (r.erase invs) hc.wf.2.1 (tagState r a) ha.tags pick (dimsOf r)
      (dimsOf_within r invs hc) act.erase.body _ _ hbody (hc.wf.2.2.1 _ hmem).2 ha.tags
  · exact (execSs_keys r hc.lists a ha.keys args act.body a a' hok.body ha.fields ha.keys
      (exec_body r act a a' args h).1).2
  · exact clash_none r a' (exec_body r act a a' args h).2

/-- `exec_abstracts`: a successful action on real data is a step of the
state graph the model checker explores (SPEC.md §12.3, §11.2). -/
theorem exec_abstracts (r : RAggregate) (invs : List (Name × LExpr)) (hc : r.Checked invs)
    (act : RAction) (hact : act ∈ r.actions) (a a' : AggVal) (args : List Value)
    (hok : RunOk r act a args) (ha : a.Wf r) (h : exec r act a args = .ok (some a')) :
    Core.Step (r.erase invs).lower ((tagState r a).alpha (r.erase invs))
      ((tagState r a').alpha (r.erase invs)) :=
  lower_steps (r.erase invs) hc.wf act.erase (List.mem_map.2 ⟨act, hact, rfl⟩) rfl
    (exec_change r act a a' args h) (hc.linear act hact) _ _ ha.tags
    (by rw [dimsOf_fun]; exact (exec_tags r hc.lists act a a' args hok ha.fields h).2)

/-- The aggregates a command can produce (§12.2): made by a `new` action
from literals (every owned list is a field, its keys are distinct, `E0246`,
and its entities are new, §7.16.3), or the result of a successful action on
one of them. -/
inductive Produced (r : RAggregate) : AggVal → Prop where
  | create (c : RCreate) (args : List Value) :
      c ∈ r.creates → FieldsIn r (create c args) → KeysOk r (create c args) →
      KeysApart r (create c args) →
      (∀ (l : Nat) (x : Nat × REntity), r.lists[l]? = some x →
        ∀ v ∈ r.entities (create c args) l, v.tags ∈ tuples x.2.starts) →
      Produced r (create c args)
  | step (act : RAction) (a a' : AggVal) (args : List Value) :
      Produced r a → act ∈ r.actions → RunOk r act a args →
      exec r act a args = .ok (some a') → Produced r a'

theorem produced_reach (r : RAggregate) (invs : List (Name × LExpr)) (hc : r.Checked invs)
    (a : AggVal) (hp : Produced r a) :
    a.Wf r ∧ Reachable (r.erase invs).lower ((tagState r a).alpha (r.erase invs)) := by
  induction hp with
  | create c args hmem hfields hkeys hapart hnew =>
    have hcreate : ({ name := c.name, start := c.start.map (·.1) } : Create) ∈
        (r.erase invs).creates := List.mem_map.2 ⟨c, hmem, rfl⟩
    have htags : (tagState r (create c args)).tags = c.start.map (·.1) := by
      simp [tagState, tagsOf, create]
    have hlists : ∀ (l : Nat) (sizes : List Nat), (r.erase invs).lists[l]? = some sizes →
        ∀ x ∈ (tagState r (create c args)).lists l, x ∈ (r.erase invs).startLines l := by
      intro l sizes hl x hx
      simp only [RAggregate.erase, List.getElem?_map] at hl
      cases hrl : r.lists[l]? with
      | none => simp [hrl] at hl
      | some y =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
        rw [dimsOf_fun]
        simp only [dimsOf, entity_eq r l y hrl]
        exact hnew l y hrl v hv
    have hwf : (tagState r (create c args)).Wf (r.erase invs) := by
      refine ⟨?_, ?_⟩
      · rw [htags]
        obtain ⟨hlen, hrange⟩ := hc.wf.2.2.2.1 _ hcreate
        refine ⟨by simpa using hlen, ?_⟩
        intro d hd hd'
        simp only [List.getElem_map]
        have := hrange d (by simpa using hd) (by simpa using hd')
        simpa using this
      · intro l sizes hl x hx
        exact hc.wf.2.2.2.2.2.2 l sizes hl x (hlists l sizes hl x hx)
    exact ⟨⟨hfields, hwf, hkeys, hapart⟩,
      .init (lower_init (r.erase invs) _ hcreate _ htags hlists)⟩
  | step act a a' args _ hact hok h ih =>
    exact ⟨exec_preserves_wf r invs hc act hact a a' args hok ih.1 h,
      .step ih.2 (exec_abstracts r invs hc act hact a a' args hok ih.1 h)⟩

/-- `run_safe`: when the model checker accepts an aggregate, no command can
produce one that breaks an invariant. Proved all the way from the executor
to the checker (`check_sound`), through `Lowering.lean`. -/
theorem run_safe (r : RAggregate) (invs : List (Name × LExpr)) (hc : r.Checked invs)
    (haccepted : (check (r.erase invs).lower).violations = [])
    (a : AggVal) (hp : Produced r a) :
    ∀ inv ∈ invs, evalOn r a none inv.2 = true := by
  intro inv hinv
  obtain ⟨hwf, hreach⟩ := produced_reach r invs hc a hp
  have hsafe := check_sound _ (lower_wf _ hc.wf) haccepted
  have hlow := hsafe _ hreach ⟨inv.1, lowerExpr (r.erase invs).layout inv.2⟩
    (List.mem_map.2 ⟨inv, hinv, rfl⟩)
  simp only at hlow
  rw [lower_expr _ hc.wf inv.2 (hc.wf.2.2.2.2.1 inv hinv) _ hwf.tags] at hlow
  rw [evalOn_eq]; exact hlow

end Entia.Run
