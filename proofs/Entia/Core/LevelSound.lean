import Entia.Core.Levels

/-!
# Levels are sound for one entity (SPEC.md §7.14.10, PLAN.md E7c)

A level (`Levels.lean`) checks an entity type `T` that owns entities as its
own machine. Here: what a run does to **one** entity of type `T` is a step
of that machine.

* `loop_step` (PROVED): a `for each` body run on one target entity is, on
  its level, one of the bodies of `targetLoop` (the one whose valuation is
  what the atoms outside the entity are worth before the step).
* `own_step` (PROVED): a change by identity of the target (`lines[k]...`
  ending in an append, drop, move or change of one of its own entities) is,
  on its level, the body `ownE` says.
* `covers_mem` (PROVED): when `covers` holds, every body `levelBodies`
  names is the body of one of the level's actions.

Putting these together over a whole action (branch paths, groups of
changes by identity per chain, every depth) and over a whole run, so that
an accepted level's invariants hold for every entity a command produces,
is the open part of E7c (PLAN.md).
-/

namespace Entia.Run
open Entia.Core

/-! ## An entity as its level sees it -/

/-- What the front end guarantees about an entity type: its owned lists are
different fields. -/
def REntity.Ok (ent : REntity) : Prop := (ent.lists.map (·.1)).Nodup

/-- An entity has a field for every owned list of its type. -/
def FieldsOk (ent : REntity) (e : Ent) : Prop :=
  ∀ l, l < ent.lists.length → (ent.list l).1 < e.fields.length

/-- The tag state of the level of `ent` for entity `e`: its states, and the
states of the entities of each of its owned lists. -/
def lv (ent : REntity) (e : Ent) : TState :=
  { tags := tagsOf e.dims,
    lists := fun l => if l < ent.lists.length then (e.items (ent.list l).1).map Value.tags else [] }

/-- The real value of an atom read outside the entity, before the step. -/
def realVal (r : RAggregate) (a : AggVal) (args : List Value) (ent : REntity) (before : Ent) :
    LExpr → Bool
  | .data l p => atomOf r a args ent before (.data l p)
  | e => evalOn r a none e

theorem list_field_ne (ent : REntity) (hok : ent.Ok) (k l : Nat) (hk : k < ent.lists.length)
    (hl : l < ent.lists.length) (hne : k ≠ l) : (ent.list k).1 ≠ (ent.list l).1 := by
  intro h
  have hk' : k < (ent.lists.map (·.1)).length := by simpa using hk
  have hl' : l < (ent.lists.map (·.1)).length := by simpa using hl
  have heq : (ent.lists.map (·.1))[k] = (ent.lists.map (·.1))[l] := by
    simp only [List.getElem_map]
    simpa [REntity.list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hl] using h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.1 hok k l hk' hl' hlt heq
  · exact List.pairwise_iff_getElem.1 hok l k hl' hk' hgt heq.symm

theorem items_setItems_self (e : Ent) (f : Nat) (items : List Value) (hf : f < e.fields.length) :
    (e.setItems f items).items f = items := by
  simp [Ent.setItems, Ent.items, List.getD_eq_getElem?_getD, List.getElem?_set_self hf,
    Value.items]

theorem items_setItems_ne (e : Ent) (f g : Nat) (items : List Value) (h : g ≠ f) :
    (e.setItems f items).items g = e.items g := by
  simp [Ent.setItems, Ent.items, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem lv_setItems (ent : REntity) (hok : ent.Ok) (e : Ent) (hfo : FieldsOk ent e) (l : Nat)
    (hl : l < ent.lists.length) (items : List Value) :
    lv ent (e.setItems (ent.list l).1 items) = (lv ent e).setList l (items.map Value.tags) := by
  simp only [lv, TState.setList, TState.mk.injEq]
  refine ⟨by trivial, ?_⟩
  funext k
  by_cases hkl : k = l
  · subst hkl
    simp [hl, items_setItems_self e _ items (hfo k hl)]
  · simp only [hkl, if_false]
    by_cases hk : k < ent.lists.length
    · simp [hk, items_setItems_ne e _ _ items (list_field_ne ent hok k l hk hl hkl)]
    · simp [hk]

theorem fieldsOk_setItems (ent : REntity) (e : Ent) (h : FieldsOk ent e) (f : Nat)
    (items : List Value) : FieldsOk ent (e.setItems f items) := by
  intro l hl; simpa [Ent.setItems] using h l hl

/-- A field that is no owned list. -/
def REntity.Plain (ent : REntity) (f : Nat) : Prop :=
  ∀ l, l < ent.lists.length → (ent.list l).1 ≠ f

theorem lv_setField (ent : REntity) (e : Ent) (f : Nat) (v : Value) (hf : ent.Plain f) :
    lv ent { e with fields := e.fields.set f v } = lv ent e := by
  simp only [lv, TState.mk.injEq]
  refine ⟨by trivial, ?_⟩
  funext k
  by_cases hk : k < ent.lists.length
  · have hne := hf k hk
    simp [hk, Ent.items, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · simp [hk]

theorem lv_setDims (ent : REntity) (e : Ent) (dims : List DimVal) :
    lv ent { e with dims := dims } = { lv ent e with tags := tagsOf dims } := rfl

/-! ## Conditions -/

/-- A condition in the target's loop body reads, in the level, what it reads
on the entity: a condition on one of the entity's own lists is exact there
(§7.14.10). -/
theorem tcond_eval (r : RAggregate) (a : AggVal) (args : List Value) (ent : REntity)
    (before : Ent) :
    ∀ c : LExpr, (tcond (realVal r a args ent before) c).evalT (lv ent before) none =
      evalOn r a (some before.dims) (c.fill (atomOf r a args ent before))
  | .is d ss => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .not e => by simp [tcond, LExpr.fill, LExpr.evalT, evalOn, tcond_eval r a args ent before e]
  | .and x y => by
    simp [tcond, LExpr.fill, LExpr.evalT, evalOn, tcond_eval r a args ent before x,
      tcond_eval r a args ent before y]
  | .or x y => by
    simp [tcond, LExpr.fill, LExpr.evalT, evalOn, tcond_eval r a args ent before x,
      tcond_eval r a args ent before y]
  | .lit b => by simp [tcond, LExpr.fill, LExpr.evalT, evalOn]
  | .all l d ss => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .any l d ss => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .each l p => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .line d ss => by simp [tcond, LExpr.fill, LExpr.evalT, lv, evalOn, stateOf_eq]
  | .sub true l d ss => by
    by_cases hl : l < ent.lists.length <;>
      simp [tcond, LExpr.fill, LExpr.evalT, lv, evalOn, atomOf, subOf, REntity.itemsOf, hl,
        stateOf_eq, List.all_map, Function.comp_def, Value.tags]
  | .sub false l d ss => by
    by_cases hl : l < ent.lists.length <;>
      simp [tcond, LExpr.fill, LExpr.evalT, lv, evalOn, atomOf, subOf, REntity.itemsOf, hl,
        stateOf_eq, List.any_map, Function.comp_def, Value.tags]
  | .data l p => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .value k => by simp [tcond, LExpr.fill, LExpr.evalT, realVal, evalOn, atomOf, subOf]

theorem ccond_eval (r : RAggregate) (a : AggVal) (args : List Value) (ent : REntity)
    (before : Ent) (t : TState) (x : Ent) (o : LExpr → Bool) :
    ∀ c : LExpr, ((ccond (realVal r a args ent before) c).fill o).evalT t (some (tagsOf x.dims)) =
      evalOn r a (some x.dims) (c.fill o)
  | .is d ss => by simp [ccond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .not e => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn, ccond_eval r a args ent before t x o e]
  | .and p q => by
    simp [ccond, LExpr.fill, LExpr.evalT, evalOn, ccond_eval r a args ent before t x o p, ccond_eval r a args ent before t x o q]
  | .or p q => by
    simp [ccond, LExpr.fill, LExpr.evalT, evalOn, ccond_eval r a args ent before t x o p, ccond_eval r a args ent before t x o q]
  | .lit b => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn]
  | .all l d ss => by simp [ccond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .any l d ss => by simp [ccond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .each l p => by simp [ccond, LExpr.fill, LExpr.evalT, realVal, evalOn]
  | .line d ss => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn, stateOf_eq]
  | .sub _ _ _ _ => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn]
  | .data _ _ => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn]
  | .value _ => by simp [ccond, LExpr.fill, LExpr.evalT, evalOn]

/-! ## A loop over one of the target's own lists -/

theorem cStmts_cons (val : LExpr → Bool) (s : EStmt) (rest : List EStmt) :
    cStmts val (s :: rest) = cStmts val [s] ++ cStmts val rest := by
  cases s <;> simp [cStmts]

/-- A change that leaves the states of the entity as they are. -/
theorem execE_dims_lists (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) (s : EStmt) (f : Nat) (hs : s.listField ent = some f) (cur cur' : Ent)
    (h : execE r ent a args before s cur = .ok cur') : cur'.dims = cur.dims := by
  obtain ⟨items, rfl⟩ := execE_lists r ent a args before s f hs cur cur' h
  rfl

mutual
theorem child_tags (r : RAggregate) (child : REntity) (a : AggVal) (args : List Value)
    (ent : REntity) (tb : Ent) (t : TState) (v : Ent) :
    ∀ (s : EStmt) (cur cur' : Ent), execE r child a args v s cur = .ok cur' →
      eachBody t (tagsOf v.dims) (atomOf r a args child v) (cStmts (realVal r a args ent tb) [s]) (tagsOf cur.dims) =
        some (tagsOf cur'.dims)
  | .move d ss tg fill, cur, cur', h => by
    simp only [execE] at h
    simp only [cStmts, eachBody, eachStmt, ← stateOf_eq]
    split at h
    · next hc =>
      have hc' : stateOf v.dims d ∈ ss := by simpa using hc
      cases h; simp [hc', tagsOf_setDim]
    · next hc =>
      have hc' : ¬ stateOf v.dims d ∈ ss := by simpa using hc
      cases h; simp [hc']
  | .set f val, cur, cur', h => by
    simp only [execE] at h; cases h; simp [cStmts, eachBody]
  | .setEach f _l p, cur, cur', h => by
    simp only [execE] at h; cases h; simp [cStmts, eachBody]
  | .ite c thn els, cur, cur', h => by
    simp only [execE] at h
    simp only [cStmts, eachBody, eachStmt, ccond_eval r a args ent tb t v (atomOf r a args child v) c]
    split at h
    · next hb => simp [hb, child_tagsAll r child a args ent tb t v thn cur cur' h]
    · next hb => simp [hb, child_tagsAll r child a args ent tb t v els cur cur' h]
  | .fail _ _, _, _, h => by simp [execE] at h
  | .add l p, cur, cur', h => by
    rw [execE_dims_lists r child a args v _ _ rfl cur cur' h]; simp [cStmts, eachBody]
  | .drop l k g del rules, cur, cur', h => by
    rw [execE_dims_lists r child a args v _ _ rfl cur cur' h]; simp [cStmts, eachBody]
  | .atMove l k d ss tg fill, cur, cur', h => by
    rw [execE_dims_lists r child a args v _ _ rfl cur cur' h]; simp [cStmts, eachBody]
  | .byKey l k c, cur, cur', h => by
    rw [execE_dims_lists r child a args v _ _ rfl cur cur' h]; simp [cStmts, eachBody]
  | .forEach l b, cur, cur', h => by
    rw [execE_dims_lists r child a args v _ _ rfl cur cur' h]; simp [cStmts, eachBody]

theorem child_tagsAll (r : RAggregate) (child : REntity) (a : AggVal) (args : List Value)
    (ent : REntity) (tb : Ent) (t : TState) (v : Ent) :
    ∀ (body : List EStmt) (cur cur' : Ent), execEs r child a args v body cur = .ok cur' →
      eachBody t (tagsOf v.dims) (atomOf r a args child v) (cStmts (realVal r a args ent tb) body) (tagsOf cur.dims) =
        some (tagsOf cur'.dims)
  | [], cur, cur', h => by simp only [execEs] at h; cases h; simp [cStmts, eachBody]
  | s :: rest, cur, cur', h => by
    simp only [execEs] at h
    split at h
    · next mid hm =>
      rw [cStmts_cons, eachBody_append, child_tags r child a args ent tb t v s cur mid hm,
        Option.bind_some]
      exact child_tagsAll r child a args ent tb t v rest mid cur' h
    · cases h
end

theorem eachIn_tags (r : RAggregate) (child : REntity) (a : AggVal) (args : List Value)
    (ent : REntity) (tb : Ent) (t : TState) (body : List EStmt) :
    ∀ (items items' : List Value),
      eachIn (fun v => execEs r child a args v body v) items = .ok items' →
      eachAll t (cStmts (realVal r a args ent tb) body) (atomsOf r a args child items) (items.map Value.tags) =
        some (items'.map Value.tags)
  | [], items', h => by simp only [eachIn] at h; cases h; rfl
  | v :: rest, items', h => by
    simp only [eachIn] at h
    split at h
    · cases h
    · next e he =>
      split at h
      · cases h
      · next done hd =>
        cases h
        have h1 := child_tagsAll r child a args ent tb t v.toEnt body v.toEnt e he
        have h2 := eachIn_tags r child a args ent tb t body rest done hd
        have h0 : atomsOf r a args child (v :: rest) 0 = atomOf r a args child v.toEnt := rfl
        have hs : (fun i => atomsOf r a args child (v :: rest) (i + 1)) =
            atomsOf r a args child rest := rfl
        simp only [List.map_cons, eachAll, h0, hs]
        rw [show v.tags = tagsOf v.toEnt.dims from rfl, h1, h2, tags_toValue]

/-! ## A loop body on one target entity -/

/-- What the front end guarantees about a loop body on an entity of type
`ent` (E0235, §7.14.3): it changes the entity's own lists only through a
nested `for each`, and sets no owned list. -/
def LoopOk (ent : REntity) : EStmt → Prop
  | .set f _ => ent.Plain f
  | .setEach f _l _ => ent.Plain f
  | .ite _ thn els => (∀ s ∈ thn, LoopOk ent s) ∧ (∀ s ∈ els, LoopOk ent s)
  | .forEach l _ => l < ent.lists.length
  | .move _ _ _ _ => True
  | .fail _ _ => True
  | _ => False

theorem tStmts_cons (val : LExpr → Bool) (s : EStmt) (rest : List EStmt) :
    tStmts val (s :: rest) = tStmts val [s] ++ tStmts val rest := by
  cases s <;> simp [tStmts]

theorem TBody.ofAppend {t : TState} {pick : Nat → Nat} {dims : Nat → List (List Nat)} :
    ∀ {xs ys : List Stmt} {c c' c'' : TState},
      TBody t pick dims xs c c' → TBody t pick dims ys c' c'' → TBody t pick dims (xs ++ ys) c c''
  | _, _, _, _, _, .nil _, h2 => h2
  | _, _, _, _, _, .cons s rest _ _ _ h1 hrest, h2 => .cons s _ _ _ _ h1 (TBody.ofAppend hrest h2)

mutual
theorem target_tags (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    ∀ (s : EStmt) (cur cur' : Ent), LoopOk ent s → FieldsOk ent cur →
      execE r ent a args before s cur = .ok cur' →
      FieldsOk ent cur' ∧
        TBody (lv ent before) pick dims (tStmts (realVal r a args ent before) [s]) (lv ent cur)
          (lv ent cur')
  | .move d ss tg fill, cur, cur', _, hfo, h => by
    simp only [execE] at h
    simp only [tStmts]
    split at h
    · next hc =>
      cases h
      refine ⟨by intro l hl; exact hfo l hl, ?_⟩
      have hsrc : ss.contains ((lv ent before).tags.getD d 0) = true := by
        simpa [lv, stateOf_eq] using hc
      refine .cons _ _ _ _ _ (TStmt.iteThen _ _ _ _ _ (by simpa [LExpr.evalT] using hsrc)
        (.cons _ _ _ _ _ (TStmt.move ⟨d, ss, tg⟩ _ hsrc) (.nil _))) (by
          have : (lv ent cur).setTag d tg =
              lv ent { cur with dims := (setDim cur.dims ent.dims before.dims args
                (fun l p => r.loopValue a l (arg args p) before.toValue) d tg fill) } := by
            simp only [lv, TState.setTag, tagsOf_setDim]; rfl
          rw [this]; exact .nil _)
    · next hc =>
      cases h
      refine ⟨hfo, .cons _ _ _ _ _ (TStmt.iteElse _ _ _ _ _ ?_ (.nil _)) (.nil _)⟩
      have : ¬ (ss.contains ((lv ent before).tags.getD d 0) = true) := by
        simpa [lv, stateOf_eq] using hc
      simpa [LExpr.evalT] using this
  | .set f v, cur, cur', hok, hfo, h => by
    simp only [LoopOk] at hok
    simp only [execE] at h; cases h
    refine ⟨by intro l hl; simpa using hfo l hl, ?_⟩
    rw [lv_setField ent cur f _ hok]
    simpa [tStmts] using (TBody.nil (lv ent cur) : TBody (lv ent before) pick dims [] _ _)
  | .setEach f _l p, cur, cur', hok, hfo, h => by
    simp only [LoopOk] at hok
    simp only [execE] at h; cases h
    refine ⟨by intro l hl; simpa using hfo l hl, ?_⟩
    rw [lv_setField ent cur f _ hok]
    simpa [tStmts] using (TBody.nil (lv ent cur) : TBody (lv ent before) pick dims [] _ _)
  | .ite c thn els, cur, cur', hok, hfo, h => by
    simp only [LoopOk] at hok
    simp only [execE] at h
    simp only [tStmts]
    obtain ⟨hthn, hels⟩ := hok
    have hc := tcond_eval r a args ent before c
    split at h
    · next hb =>
      obtain ⟨hfo', hb'⟩ := target_tagsAll r ent hent a args before pick dims thn cur cur' hthn hfo h
      exact ⟨hfo', .cons _ _ _ _ _ (TStmt.iteThen _ _ _ _ _ (by rw [hc]; exact hb) hb') (.nil _)⟩
    · next hb =>
      obtain ⟨hfo', hb'⟩ := target_tagsAll r ent hent a args before pick dims els cur cur' hels hfo h
      exact ⟨hfo', .cons _ _ _ _ _ (TStmt.iteElse _ _ _ _ _ (by rw [hc]; simpa using hb) hb')
        (.nil _)⟩
  | .fail _ _, _, _, _, _, h => by simp [execE] at h
  | .forEach l b, cur, cur', hl, hfo, h => by
    simp only [LoopOk] at hl
    simp only [execE] at h
    split at h
    · cases h
    · next items hitems =>
      cases h
      refine ⟨fieldsOk_setItems ent cur hfo _ _, ?_⟩
      rw [lv_setItems ent hent cur hfo l hl]
      simp only [tStmts]
      refine .cons _ _ _ _ _ (TStmt.forEach l _
        (atomsOf r a args (ent.list l).2 (before.items (ent.list l).1)) _ _ ?_) (.nil _)
      have := eachIn_tags r (ent.list l).2 a args ent before (lv ent before) b _ items hitems
      simpa [lv, hl] using this
  | .add _ _, _, _, hok, _, _ => by simp [LoopOk] at hok
  | .drop _ _ _ _ _, _, _, hok, _, _ => by simp [LoopOk] at hok
  | .atMove _ _ _ _ _ _, _, _, hok, _, _ => by simp [LoopOk] at hok
  | .byKey _ _ _, _, _, hok, _, _ => by simp [LoopOk] at hok

theorem target_tagsAll (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    ∀ (body : List EStmt) (cur cur' : Ent), (∀ s ∈ body, LoopOk ent s) → FieldsOk ent cur →
      execEs r ent a args before body cur = .ok cur' →
      FieldsOk ent cur' ∧
        TBody (lv ent before) pick dims (tStmts (realVal r a args ent before) body) (lv ent cur)
          (lv ent cur')
  | [], cur, cur', _, hfo, h => by
    simp only [execEs] at h; cases h
    have hnil : TBody (lv ent before) pick dims [] (lv ent cur) (lv ent cur) := .nil _
    exact ⟨hfo, by simpa [tStmts] using hnil⟩
  | s :: rest, cur, cur', hok, hfo, h => by
    simp only [execEs] at h
    split at h
    · next mid hm =>
      obtain ⟨hfo1, h1⟩ := target_tags r ent hent a args before pick dims s cur mid
        (hok s (by simp)) hfo hm
      obtain ⟨hfo2, h2⟩ := target_tagsAll r ent hent a args before pick dims rest mid cur'
        (fun x hx => hok x (by simp [hx])) hfo1 h
      rw [tStmts_cons]
      exact ⟨hfo2, TBody.ofAppend h1 h2⟩
    · cases h
end

/-! ## Valuations -/

theorem tcond_congr (v w : LExpr → Bool) :
    ∀ c : LExpr, (∀ e ∈ foreignT c, v e = w e) → tcond v c = tcond w c
  | .is d ss, h => by simp [tcond, foreignT] at *; rw [h]
  | .not e, h => by simp only [tcond, foreignT] at *; rw [tcond_congr v w e h]
  | .and x y, h => by
    simp only [tcond, foreignT, List.mem_append] at *
    rw [tcond_congr v w x (fun e he => h e (.inl he)), tcond_congr v w y (fun e he => h e (.inr he))]
  | .or x y, h => by
    simp only [tcond, foreignT, List.mem_append] at *
    rw [tcond_congr v w x (fun e he => h e (.inl he)), tcond_congr v w y (fun e he => h e (.inr he))]
  | .lit b, _ => rfl
  | .all l d ss, h => by simp [tcond, foreignT] at *; rw [h]
  | .any l d ss, h => by simp [tcond, foreignT] at *; rw [h]
  | .each l p, h => by simp [tcond, foreignT] at *; rw [h]
  | .line d ss, _ => rfl
  | .sub true _ _ _, _ => rfl
  | .sub false _ _ _, _ => rfl
  | .data l p, h => by simp [tcond, foreignT] at *; rw [h]
  | .value k, h => by simp [tcond, foreignT] at *; rw [h]

theorem ccond_congr (v w : LExpr → Bool) :
    ∀ c : LExpr, (∀ e ∈ foreignT c, v e = w e) → ccond v c = ccond w c
  | .is d ss, h => by simp [ccond, foreignT] at *; rw [h]
  | .not e, h => by simp only [ccond, foreignT] at *; rw [ccond_congr v w e h]
  | .and x y, h => by
    simp only [ccond, foreignT, List.mem_append] at *
    rw [ccond_congr v w x (fun e he => h e (.inl he)), ccond_congr v w y (fun e he => h e (.inr he))]
  | .or x y, h => by
    simp only [ccond, foreignT, List.mem_append] at *
    rw [ccond_congr v w x (fun e he => h e (.inl he)), ccond_congr v w y (fun e he => h e (.inr he))]
  | .lit b, _ => rfl
  | .all l d ss, h => by simp [ccond, foreignT] at *; rw [h]
  | .any l d ss, h => by simp [ccond, foreignT] at *; rw [h]
  | .each l p, h => by simp [ccond, foreignT] at *; rw [h]
  | .line d ss, _ => rfl
  | .sub _ _ _ _, _ => rfl
  | .data _ _, _ => rfl
  | .value _, _ => rfl

theorem cStmts_congr (v w : LExpr → Bool) :
    ∀ body : List EStmt, (∀ e ∈ foreignC body, v e = w e) → cStmts v body = cStmts w body
  | [], _ => by simp [cStmts]
  | .move d ss t fill :: rest, h => by
    simp only [cStmts, foreignC] at *; rw [cStmts_congr v w rest h]
  | .ite c thn els :: rest, h => by
    simp only [cStmts, foreignC, List.mem_append] at *
    rw [ccond_congr v w c (fun e he => h e (.inl (.inl (.inl he)))),
      cStmts_congr v w thn (fun e he => h e (.inl (.inl (.inr he)))),
      cStmts_congr v w els (fun e he => h e (.inl (.inr he))),
      cStmts_congr v w rest (fun e he => h e (.inr he))]
  | .set _ _ :: rest, h | .setEach _ _l _ :: rest, h | .fail _ _ :: rest, h | .add _ _ :: rest, h
  | .drop _ _ _ _ _ :: rest, h | .atMove _ _ _ _ _ _ :: rest, h | .byKey _ _ _ :: rest, h
  | .forEach _ _ :: rest, h => by
    simp only [cStmts, foreignC] at *; exact cStmts_congr v w rest h

theorem tStmts_congr (v w : LExpr → Bool) :
    ∀ body : List EStmt, (∀ e ∈ foreignB body, v e = w e) → tStmts v body = tStmts w body
  | [], _ => by simp [tStmts]
  | .move d ss t fill :: rest, h => by
    simp only [tStmts, foreignB] at *; rw [tStmts_congr v w rest h]
  | .ite c thn els :: rest, h => by
    simp only [tStmts, foreignB, List.mem_append] at *
    rw [tcond_congr v w c (fun e he => h e (.inl (.inl (.inl he)))),
      tStmts_congr v w thn (fun e he => h e (.inl (.inl (.inr he)))),
      tStmts_congr v w els (fun e he => h e (.inl (.inr he))),
      tStmts_congr v w rest (fun e he => h e (.inr he))]
  | .forEach l b :: rest, h => by
    simp only [tStmts, foreignB, List.mem_append] at *
    rw [cStmts_congr v w b (fun e he => h e (.inl he)),
      tStmts_congr v w rest (fun e he => h e (.inr he))]
  | .set _ _ :: rest, h | .setEach _ _l _ :: rest, h | .fail _ _ :: rest, h | .add _ _ :: rest, h
  | .drop _ _ _ _ _ :: rest, h | .atMove _ _ _ _ _ _ :: rest, h | .byKey _ _ _ :: rest, h => by
    simp only [tStmts, foreignB] at *; exact tStmts_congr v w rest h

theorem valuations_complete (w : LExpr → Bool) :
    ∀ atoms : List LExpr, ∃ v ∈ valuations atoms, ∀ e ∈ atoms, v e = w e
  | [] => ⟨fun _ => false, by simp [valuations], by simp⟩
  | x :: rest => by
    obtain ⟨v, hv, hagree⟩ := valuations_complete w rest
    refine ⟨fun e => if e = x then w x else v e, ?_, ?_⟩
    · simp only [valuations, List.mem_flatMap]
      refine ⟨v, hv, ?_⟩
      cases hw : w x
      · simp
      · simp
    · intro e he
      by_cases hex : e = x
      · subst hex; simp
      · simp only [hex, if_false]
        exact hagree e (by simpa [hex] using he)

/-- `loop_step`: a `for each` body run on one target entity before its
step is, on the entity's level, one of the bodies of `targetLoop`. -/
theorem loop_step (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (v v' : Ent) (body : List EStmt) (hok : ∀ s ∈ body, LoopOk ent s)
    (hfo : FieldsOk ent v) (h : execEs r ent a args v body v = .ok v')
    (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    ∃ b ∈ targetLoop body, TBody (lv ent v) pick dims b (lv ent v) (lv ent v') := by
  obtain ⟨val, hval, hagree⟩ := valuations_complete (realVal r a args ent v) (foreignB body)
  refine ⟨tStmts val body, List.mem_map.2 ⟨val, hval, rfl⟩, ?_⟩
  rw [tStmts_congr val (realVal r a args ent v) body hagree]
  exact (target_tagsAll r ent hent a args v pick dims body v v' hok hfo h).2

/-! ## A change by identity of the target -/

/-- What the front end guarantees about a change by identity of an entity
of type `ent` (§7.14.3, §7.14.10): it names one of its own lists; a change
of one of their entities leaves that entity's states alone (its moves are
`atMove`); an appended entity is new. -/
def OwnOk (ent : REntity) (args : List Value) : EStmt → Prop
  | .add l p => l < ent.lists.length ∧ (arg args p).tags ∈ tuples (ent.list l).2.starts
  | .drop l _ _ _ _ => l < ent.lists.length
  | .atMove l _ _ _ _ _ => l < ent.lists.length
  | .byKey l _ c => l < ent.lists.length ∧
      ((∃ f, c.listField (ent.list l).2 = some f) ∨ ∃ f v, c = .set f v)
  | .set f _ => ent.Plain f
  | _ => False

/-- The position a change by identity of the target names in list `l`. -/
def keyPos (ent : REntity) (before : Ent) (args : List Value) (l k : Nat) : Nat :=
  (findKey (ent.list l).2 (before.items (ent.list l).1) (arg args k)).getD 0

/-- The key a change by identity names, with its list. -/
def EStmt.keyOf : EStmt → Option (Nat × Nat)
  | .drop l k _ _ _ => some (l, k)
  | .atMove l k _ _ _ _ => some (l, k)
  | .byKey l k _ => some (l, k)
  | _ => none

theorem findKey_lt (ent : REntity) (items : List Value) (k : Value) (i : Nat)
    (h : findKey ent items k = some i) : i < items.length :=
  findIdx_lt _ items i h

/-- `own_step`: a change by identity of the target, run on it, is on its
level the body `ownE` says, with `pick` at the entity it names. -/
theorem own_step (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before cur cur' : Ent) (c : EStmt) (hok : OwnOk ent args c)
    (hfo : FieldsOk ent cur) (pick : Nat → Nat) (dims : Nat → List (List Nat))
    (hdims : ∀ l, l < ent.lists.length → dims l = tuples (ent.list l).2.starts)
    (hpick : ∀ l k, c.keyOf = some (l, k) → pick l = keyPos ent before args l k)
    (h : execE r ent a args before c cur = .ok cur') :
    FieldsOk ent cur' ∧ TBody (lv ent before) pick dims (ownE c) (lv ent cur) (lv ent cur') := by
  cases c with
  | add l p =>
    obtain ⟨hl, hnew⟩ := hok
    simp only [execE] at h
    split at h
    · cases h
    · cases h
      refine ⟨fieldsOk_setItems ent cur hfo _ _, ?_⟩
      rw [lv_setItems ent hent cur hfo l hl]
      have := TStmt.append (t := lv ent before) (pick := pick) (dims := dims) l _ (lv ent cur)
        (by rw [hdims l hl]; exact hnew)
      simp only [ownE]
      refine .cons _ _ _ _ _ ?_ (.nil _)
      simpa [lv, hl] using this
  | drop l k g del rules =>
    simp only [OwnOk] at hok
    simp only [execE] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
        refine ⟨fieldsOk_setItems ent cur hfo _ _, ?_⟩
        rw [lv_setItems ent hent cur hfo (l := l) hok]
        have hlt := findKey_lt _ _ _ _ hfind
        have := TStmt.remove (t := lv ent before) (pick := pick)
          (dims := dims) l i (lv ent cur)
          (by simpa [lv, hok] using hlt)
        simp only [ownE]
        refine .cons _ _ _ _ _ ?_ (.nil _)
        simpa [lv, hok, map_eraseIdx'] using this
      · cases h
  | atMove l k d ss tg fill =>
    simp only [OwnOk] at hok
    simp only [execE] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · next hc =>
        cases h
        refine ⟨fieldsOk_setItems ent cur hfo _ _, ?_⟩
        rw [lv_setItems ent hent cur hfo (l := l) hok]
        have hlt := findKey_lt _ _ _ _ hfind
        have hp : pick l = i := by
          rw [hpick l k rfl]; simp [keyPos, hfind]
        have := TStmt.line (t := lv ent before) (pick := pick)
          (dims := dims) l d ss tg (lv ent cur)
          (by rw [hp]; simpa [lv, hok] using hlt)
          (by
            have hll : (lv ent before).lists l = (before.items (ent.list l).1).map Value.tags := by
              simp [lv, hok]
            rw [hp, hll, getD_map_tags, Value.tags, ← stateOf_eq]
            simpa using hc)
        simp only [ownE]
        refine .cons _ _ _ _ _ ?_ (.nil _)
        rw [hp] at this
        have hres : ((cur.items (ent.list l).1).set i
              (Ent.toValue { ((cur.items (ent.list l).1).getD i Value.none).toEnt with
                dims := setDim ((cur.items (ent.list l).1).getD i Value.none).toEnt.dims
                  (ent.list l).2.dims
                  (((before.items (ent.list l).1).getD i Value.none).toEnt.dims) args noPick d tg fill
                })).map Value.tags =
            ((lv ent cur).lists l).set i ((((lv ent cur).lists l).getD i []).set d tg) := by
          simp only [lv, hok, if_true]
          rw [List.map_set, getD_map_tags, tags_toValue, tagsOf_setDim]; rfl
        rw [hres]; exact this
      · cases h
  | byKey l k c2 =>
    obtain ⟨hl, hc2⟩ := hok
    simp only [execE] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
      · next e2 he2 =>
        cases h
        refine ⟨fieldsOk_setItems ent cur hfo _ _, ?_⟩
        rw [lv_setItems ent hent cur hfo l hl]
        have hlt := findKey_lt _ _ _ _ hfind
        have hp : pick l = i := by
          rw [hpick l k rfl]; simp [keyPos, hfind]
        have hsame : e2.dims = ((cur.items (ent.list l).1).getD i Value.none).toEnt.dims := by
          rcases hc2 with ⟨f, hf⟩ | ⟨f, v, rfl⟩
          · exact execE_dims_lists r _ a args _ c2 f hf _ _ he2
          · simp only [execE] at he2; cases he2; rfl
        have hres : ((cur.items (ent.list l).1).set i e2.toValue).map Value.tags =
            (lv ent cur).lists l := by
          simp only [lv, hl, if_true]
          rw [List.map_set, tags_toValue, hsame]
          by_cases hi : i < (cur.items (ent.list l).1).length
          · apply List.ext_getElem?
            intro n
            by_cases hn : i = n
            · subst hn
              simp [hi, Value.tags, List.getD_eq_getElem?_getD]
            · simp [List.getElem?_set_ne hn]
          · rw [List.set_eq_of_length_le (by simpa using Nat.le_of_not_lt hi)]
        rw [hres, TState.setList_self]
        simp only [ownE]
        exact .cons _ _ _ _ _ (TStmt.touch l _ (by rw [hp]; simpa [lv, hl] using hlt)) (.nil _)
  | set f v =>
    simp only [OwnOk] at hok
    simp only [execE] at h; cases h
    refine ⟨by intro l hl; simpa using hfo l hl, ?_⟩
    rw [lv_setField ent cur f _ hok]; exact .nil _
  | move _ _ _ _ => simp [OwnOk] at hok
  | ite _ _ _ => simp [OwnOk] at hok
  | fail _ _ => simp [OwnOk] at hok
  | forEach _ _ => simp [OwnOk] at hok
  | setEach _ _ _ => simp [OwnOk] at hok

/-! ## What `covers` gives -/

/-- `covers_mem`: when `covers` holds, every non-empty body that an action
can be, seen from one entity of type `T`, is the body of an action of the
level whose guard always holds. -/
theorem covers_mem (T : Name) (program : List RAggregate) (lvl : LAggregate)
    (h : covers T program lvl = true) (r : RAggregate) (hr : r ∈ program) (act : RAction)
    (hact : act ∈ r.actions) (hdel : act.delete = false) (b : List Stmt)
    (hb : b ∈ levelBodies T r act) :
    ∃ x ∈ lvl.actions, x.guard = .lit true ∧ x.body = b := by
  simp only [covers, List.all_eq_true] at h
  have h1 := h r hr act hact
  simp only [hdel, Bool.false_or, List.all_eq_true] at h1
  obtain ⟨x, hx, hxb⟩ := List.any_eq_true.1 (h1 b hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxb
  exact ⟨x, hx, hxb.1, Stmt.sameAll_eq _ _ hxb.2⟩

end Entia.Run
