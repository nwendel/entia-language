import Entia.Core.Bare

/-!
# The entities of loops at any depth (SPEC.md §7.12.13, §7.45.9)

A loop nested in a `for each` is at one entity of every loop around it at
once: a *stack*, its own entity first, the outermost loop's last. The step
of an action reads them as its first parameters. The run works a value out
for every stack and finds it again by the entity alone (`pickEach`), so
the two agree when every entity is under one stack (`OneStack`), as the
identities of an entity type are unique in the whole aggregate
(§7.14.10).
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-! ## The paths of loops -/

/-- Path `q` names owned lists below an entity of type `ent`, each one
there is. -/
def PathIn (ent : REntity) : List Nat → Prop
  | [] => True
  | i :: q => i < ent.lists.length ∧ PathIn (ent.list i).2 q

theorem mem_listPaths : ∀ (lists : List (Nat × REntity)) (i0 : Nat) (q : List Nat),
    q ∈ REntity.listPaths lists i0 → ∃ k, ∃ hk : k < lists.length, ∃ rest,
      q = (i0 + k) :: rest ∧ (rest = [] ∨ rest ∈ (lists[k]'hk).2.paths)
  | [], _, _, h => by simp [REntity.listPaths] at h
  | (f, e) :: rest, i0, q, h => by
    simp only [REntity.listPaths, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_map] at h
    rcases h with h | ⟨r, hr, rfl⟩ | h
    · exact ⟨0, by simp, [], by simp [h], Or.inl rfl⟩
    · exact ⟨0, by simp, r, by simp, Or.inr (by simpa using hr)⟩
    · obtain ⟨k, hk, r, hq, hr⟩ := mem_listPaths rest (i0 + 1) q h
      exact ⟨k + 1, by simp; omega, r, by rw [hq]; congr 1; omega, by simpa using hr⟩

theorem mem_paths (ent : REntity) (q : List Nat) (h : q ∈ ent.paths) :
    ∃ i rest, q = i :: rest ∧ i < ent.lists.length ∧ (rest = [] ∨ rest ∈ (ent.list i).2.paths) := by
  obtain ⟨n, k, d, s, lists⟩ := ent
  simp only [REntity.paths] at h
  obtain ⟨i, hi, rest, rfl, hr⟩ := mem_listPaths lists 0 q h
  refine ⟨i, rest, by simp, hi, ?_⟩
  simpa [REntity.list, List.getD_eq_getElem?_getD, hi] using hr

theorem pathIn_of_mem : ∀ (q : List Nat) (ent : REntity), q ∈ ent.paths → PathIn ent q
  | [], ent, h => trivial
  | i :: q, ent, h => by
    obtain ⟨i', rest, hq, hi, hr⟩ := mem_paths ent _ h
    simp only [List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    refine ⟨hi, ?_⟩
    rcases hr with rfl | hr
    · trivial
    · exact pathIn_of_mem q _ hr

theorem mem_nestedPaths {lists : List (Nat × REntity)} {o : Nat} {q : List Nat}
    (h : o :: q ∈ nestedPaths lists) :
    o < lists.length ∧ q ≠ [] ∧ PathIn (lists.getD o default).2 q := by
  simp only [nestedPaths, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨o', ho, p, hp, he⟩ := h
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨ho, ?_, pathIn_of_mem _ _ hp⟩
  obtain ⟨i, rest, rfl, _⟩ := mem_paths _ _ hp
  simp

theorem loopValue_path {r : RAggregate} {a : AggVal} {l o : Nat} {q : List Nat}
    (h : (loopPaths r.lists)[l]? = some (o :: q)) (xs v : Value) :
    r.loopValue a l xs v = pickEach (r.pathItems a (o :: q)) (flatN q.length xs.items) v := by
  simp [RAggregate.loopValue, RAggregate.loopItems, RAggregate.loopDepth, h]

/-- A loop's path `o :: q` is below owned list `o`, along owned lists. -/
theorem mem_loopPaths {lists : List (Nat × REntity)} {o : Nat} {q : List Nat}
    (h : o :: q ∈ loopPaths lists) : o < lists.length ∧ PathIn (lists.getD o default).2 q := by
  simp only [loopPaths, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ⟨o', ho, he⟩ | h
  · simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨ho, trivial⟩
  · obtain ⟨ho, _, hin⟩ := mem_nestedPaths h
    exact ⟨ho, hin⟩

/-! ## Stacks -/

/-- The stacks at path `q` below entity `w` of type `ent`, `S` being the
entities of the loops around `w`: in the order of `REntity.under`. -/
def stacks (ent : REntity) (S : List Value) (w : Value) : List Nat → List (List Value)
  | [] => [w :: S]
  | i :: q => (ent.itemsOf w.toEnt i).flatMap fun v => stacks (ent.list i).2 (w :: S) v q

/-- The stacks of the loop at path `o :: q` of the aggregate. -/
def stacksOf (r : RAggregate) (a : AggVal) (o : Nat) (q : List Nat) : List (List Value) :=
  (r.entities a o).flatMap fun w => stacks (r.entity o) [] w q

theorem stacks_heads : ∀ (q : List Nat) (ent : REntity) (S : List Value) (w : Value),
    (stacks ent S w q).map (·.headD .none) = ent.under w q
  | [], _, _, _ => by simp [stacks, REntity.under]
  | i :: q, ent, S, w => by
    simp only [stacks, REntity.under, List.map_flatMap, stacks_heads q]

theorem stacksOf_heads (r : RAggregate) (a : AggVal) (o : Nat) (q : List Nat) :
    (stacksOf r a o q).map (·.headD .none) = r.pathItems a (o :: q) := by
  simp only [stacksOf, RAggregate.pathItems, List.map_flatMap, stacks_heads]

theorem stacks_length : ∀ (q : List Nat) (ent : REntity) (S : List Value) (w : Value) (s),
    s ∈ stacks ent S w q → s.length = S.length + q.length + 1
  | [], _, _, _, s, h => by simp only [stacks, List.mem_singleton] at h; subst h; simp
  | i :: q, ent, S, w, s, h => by
    simp only [stacks, List.mem_flatMap] at h
    obtain ⟨v, _, h⟩ := h
    have := stacks_length q _ _ _ s h
    simp at this ⊢; omega

theorem stacksOf_length {r : RAggregate} {a : AggVal} {o : Nat} {q : List Nat} {s : List Value}
    (h : s ∈ stacksOf r a o q) : s.length = q.length + 1 := by
  simp only [stacksOf, List.mem_flatMap] at h
  obtain ⟨w, _, h⟩ := h
  simpa using stacks_length q _ _ _ s h

/-- The entity type at path `q` below one of type `ent`. -/
def entUnder (ent : REntity) : List Nat → REntity
  | [] => ent
  | i :: q => entUnder (ent.list i).2 q

theorem entUnder_append (l : Nat) : ∀ (q : List Nat) (ent : REntity),
    entUnder ent (q ++ [l]) = ((entUnder ent q).list l).2
  | [], _ => rfl
  | _ :: q, _ => entUnder_append l q _

/-- One loop further in: an entity of the innermost entity's own list. -/
theorem stacks_push (l : Nat) : ∀ (q : List Nat) (ent : REntity) (S : List Value) (w : Value)
    (s : List Value) (v : Value), s ∈ stacks ent S w q →
    v ∈ (entUnder ent q).itemsOf (s.headD .none).toEnt l → (v :: s) ∈ stacks ent S w (q ++ [l])
  | [], ent, S, w, s, v, hs, hv => by
    simp only [stacks, List.mem_singleton] at hs
    subst hs
    simp only [List.nil_append, stacks, List.mem_flatMap, List.mem_singleton]
    exact ⟨v, by simpa [entUnder] using hv, rfl⟩
  | i :: q, ent, S, w, s, v, hs, hv => by
    simp only [stacks, List.mem_flatMap] at hs
    obtain ⟨u, hu, hs⟩ := hs
    simp only [List.cons_append, stacks, List.mem_flatMap]
    exact ⟨u, hu, stacks_push l q _ _ _ s v hs hv⟩

theorem stacksOf_push {r : RAggregate} {a : AggVal} {o l : Nat} {q : List Nat} {s : List Value}
    {v : Value} (hs : s ∈ stacksOf r a o q)
    (hv : v ∈ (entUnder (r.entity o) q).itemsOf (s.headD .none).toEnt l) :
    (v :: s) ∈ stacksOf r a o (q ++ [l]) := by
  simp only [stacksOf, List.mem_flatMap] at hs ⊢
  obtain ⟨w, hw, hs⟩ := hs
  exact ⟨w, hw, stacks_push l q _ _ _ s v hs hv⟩

/-- Every entity is under one stack: an identity is in the aggregate once
per entity type (§7.14.10). Assumed by the theorems; that
`clashDeep r a = none` gives it is an open obligation in PLAN.md (step 4). -/
def OneStack (r : RAggregate) (a : AggVal) : Prop :=
  ∀ o q s s', s ∈ stacksOf r a o q → s' ∈ stacksOf r a o q →
    s.headD .none = s'.headD .none → s = s'

/-- Every entity at any depth is an entity value. -/
def AllEnts (r : RAggregate) (a : AggVal) : Prop :=
  ∀ o w q v, w ∈ r.entities a o → v ∈ (r.entity o).under w q → v.toEnt.toValue = v

theorem AllEnts.head {r : RAggregate} {a : AggVal} (h : AllEnts r a) {o : Nat} {q : List Nat}
    {s : List Value} (hs : s ∈ stacksOf r a o q) :
    (s.headD .none).toEnt.toValue = s.headD .none := by
  simp only [stacksOf, List.mem_flatMap] at hs
  obtain ⟨w, hw, hs⟩ := hs
  apply h o w q _ hw
  rw [← stacks_heads q _ [] w]
  exact List.mem_map_of_mem hs

theorem stacks_under (q' : List Nat) : ∀ (q : List Nat) (ent : REntity) (S : List Value) (w : Value)
    (s : List Value) (x : Value), s ∈ stacks ent S w q →
    x ∈ (entUnder ent q).under (s.headD .none) q' → x ∈ ent.under w (q ++ q')
  | [], ent, S, w, s, x, hs, hx => by
    simp only [stacks, List.mem_singleton] at hs
    subst hs
    simpa [entUnder] using hx
  | i :: q, ent, S, w, s, x, hs, hx => by
    simp only [stacks, List.mem_flatMap] at hs
    obtain ⟨u, hu, hs⟩ := hs
    simp only [List.cons_append, REntity.under, List.mem_flatMap]
    exact ⟨u, hu, stacks_under q' q _ _ _ s x hs hx⟩

theorem AllEnts.below {r : RAggregate} {a : AggVal} (h : AllEnts r a) {o : Nat} {q : List Nat}
    {s : List Value} (hs : s ∈ stacksOf r a o q) (q' : List Nat) (x : Value)
    (hx : x ∈ (entUnder (r.entity o) q).under (s.headD .none) q') : x.toEnt.toValue = x := by
  simp only [stacksOf, List.mem_flatMap] at hs
  obtain ⟨w, hw, hs⟩ := hs
  exact h o w (q ++ q') x hw (stacks_under q' q _ _ _ s x hs hx)

/-! ## The values of a loop at any depth -/

/-- The value of a loop at path `q` below an entity of type `ent`, as the
outermost loop works it out per entity (`peelVal` takes it apart). -/
def nestValue (ent : REntity) : List Nat → Expr → Expr
  | [], item => item
  | i :: q, item => .listMap (.field (.param 0) (ent.list i).1) (nestValue (ent.list i).2 q item)

/-- The fields that hold the lists along path `q` below `ent`. -/
def pathFields (ent : REntity) : List Nat → List Nat
  | [] => []
  | i :: q => (ent.list i).1 :: pathFields (ent.list i).2 q

theorem pathFields_length : ∀ (q : List Nat) (ent : REntity), (pathFields ent q).length = q.length
  | [], _ => rfl
  | _ :: q, _ => by simp [pathFields, pathFields_length q]

theorem pathFields_append (l : Nat) : ∀ (q : List Nat) (ent : REntity),
    pathFields ent (q ++ [l]) = pathFields ent q ++ [((entUnder ent q).list l).1]
  | [], _ => rfl
  | _ :: q, _ => by simp [pathFields, entUnder, pathFields_append l q]

theorem peelVal_eq : ∀ (q : List Nat) (ent : REntity) (v item : Expr),
    peelVal (pathFields ent q) v = some item → v = nestValue ent q item
  | [], _, v, item, h => by simpa [pathFields, peelVal, nestValue] using h
  | i :: q, ent, v, item, h => by
    simp only [pathFields] at h
    unfold peelVal at h
    split at h
    · contradiction
    · rename_i f fs g inner heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      split at h
      · rename_i hf
        rw [nestValue, ← peelVal_eq q _ inner item h]
        simp only [beq_iff_eq] at hf
        rw [hf]
      · cases h
    · cases h

theorem mapM_append_ok {α : Type} (F : α → Except Failure Value) :
    ∀ (as bs : List α) (xs ys : List Value), as.mapM F = .ok xs → bs.mapM F = .ok ys →
      (as ++ bs).mapM F = .ok (xs ++ ys)
  | [], _, xs, ys, ha, hb => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ha; subst ha; simpa using hb
  | a :: as, bs, xs, ys, ha, hb => by
    simp only [List.mapM_cons] at ha
    obtain ⟨x, hx, ha⟩ := bind_ok ha
    obtain ⟨xs', hxs', ha⟩ := bind_ok ha
    simp only [pure, Except.pure, Except.ok.injEq] at ha
    subst ha
    simp [List.mapM_cons, hx, mapM_append_ok F as bs xs' ys hxs' hb, bind, Except.bind, pure,
      Except.pure]

/-- One map per item over its own list: the values of all the lists in
order, when each item's map gives one list of them. -/
theorem mapM_flatMap {α β : Type} (G : α → List β) (E : α → Except Failure Value)
    (F : β → Except Failure Value) :
    ∀ (ps : List α) (xs : List Value),
      (∀ p, p ∈ ps → ∀ out, E p = .ok out → ∃ ys, (G p).mapM F = .ok ys ∧ out = .list ys) →
      ps.mapM E = .ok xs → (ps.flatMap G).mapM F = .ok (xs.flatMap Value.items)
  | [], xs, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | p :: ps, xs, hE, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨out, hout, h⟩ := bind_ok h
    obtain ⟨outs, houts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨ys, hys, rfl⟩ := hE p (by simp) out hout
    simp only [List.flatMap_cons, Value.items]
    exact mapM_append_ok F _ _ _ _ hys
      (mapM_flatMap G E F ps outs (fun q hq => hE q (List.mem_cons_of_mem p hq)) houts)


/-- §7.12.13, one rule at every depth: for entities each with the entities
of the loops around it, the values of the loop at path `q` below them,
flattened `q.length` times, are the values of `item` on every stack there,
in order. -/
theorem nest_map (call : Nat → List Value → Except Failure Value) (PW lk : List Value)
    (item : Expr) :
    ∀ (q : List Nat) (ent : REntity) (ps : List (Value × List Value)) (xs : List Value),
      PathIn ent q →
      (∀ p, p ∈ ps → ∀ q' v, v ∈ ent.under p.1 q' → v.toEnt.toValue = v) →
      ps.mapM (fun p => eval call (p.1 :: p.2 ++ PW) lk (nestValue ent q item)) = .ok xs →
      (ps.flatMap fun p => stacks ent p.2 p.1 q).mapM (fun s => eval call (s ++ PW) lk item) =
        .ok (flatN q.length xs)
  | [], ent, ps, xs, _, _, h => by
    have single : ∀ zs : List (Value × List Value),
        (zs.flatMap fun p => [p.1 :: p.2]) = zs.map fun p => p.1 :: p.2 := by
      intro zs
      induction zs with
      | nil => rfl
      | cons z zs ih => simp [List.flatMap_cons, ih]
    have : (ps.flatMap fun p => stacks ent p.2 p.1 []) = ps.map fun p => p.1 :: p.2 := single ps
    rw [this, List.mapM_map]
    exact h
  | i :: q, ent, ps, xs, hpath, hps, h => by
    obtain ⟨hi, hq⟩ := hpath
    let ps' := ps.flatMap fun p => (ent.itemsOf p.1.toEnt i).map fun u => (u, p.1 :: p.2)
    have hst : (ps.flatMap fun p => stacks ent p.2 p.1 (i :: q)) =
        ps'.flatMap fun p => stacks (ent.list i).2 p.2 p.1 q := by
      simp [ps', stacks, List.flatMap_assoc, List.flatMap_map]
    have hmap : ps'.mapM (fun p => eval call (p.1 :: p.2 ++ PW) lk
        (nestValue (ent.list i).2 q item)) = .ok (xs.flatMap Value.items) := by
      apply mapM_flatMap _ (fun p => eval call (p.1 :: p.2 ++ PW) lk (nestValue ent (i :: q) item))
        _ ps xs _ h
      intro p hp out hout
      have hwf := hps p hp [] p.1 (by simp [REntity.under])
      generalize hT : p.1.toEnt = T at hwf
      obtain ⟨n, fs, ds⟩ := T
      simp only [nestValue, eval] at hout
      obtain ⟨lv, hlv, hout⟩ := bind_ok hout
      obtain ⟨ys, hys, hout⟩ := bind_ok hout
      simp only [pure, Except.pure, Except.ok.injEq] at hout
      subst hout
      rw [← hwf] at hlv
      simp only [eval, List.cons_append, List.getElem?_cons_zero, Ent.toValue, ok_bind] at hlv
      refine ⟨ys, ?_, rfl⟩
      have hitems : ent.itemsOf ⟨n, fs, ds⟩ i = lv.items := by
        simp only [pure, Except.pure, Except.ok.injEq] at hlv
        subst hlv
        simp [REntity.itemsOf, hi, Ent.items]
      rw [List.mapM_map, hitems]
      exact hys
    rw [hst]
    exact nest_map call PW lk item q (ent.list i).2 ps' (xs.flatMap Value.items) hq
      (by
        intro p' hp' q' v hv
        simp only [ps', List.mem_flatMap, List.mem_map] at hp'
        obtain ⟨p, hp, u, hu, rfl⟩ := hp'
        refine hps p hp (i :: q') v ?_
        simp only [REntity.under, List.mem_flatMap]
        exact ⟨u, hu, hv⟩) hmap

/-- Where every entity is under one stack, the value found for an entity
is the one worked out for its stack. -/
theorem pick_stack (F : List Value → Except Failure Value) :
    ∀ (ss : List (List Value)) (xs : List Value), ss.mapM F = .ok xs →
      (∀ s s', s ∈ ss → s' ∈ ss → s.headD .none = s'.headD .none → s = s') →
      ∀ s, s ∈ ss → F s = .ok (pickEach (ss.map (·.headD .none)) xs (s.headD .none))
  | [], _, _, _, s, hs => by simp at hs
  | t :: ss, xs, h, hone, s, hs => by
    simp only [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hys, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [List.map_cons, pickEach]
    split
    · rename_i hsame
      rw [hone s t hs (by simp) (same_sound _ _ hsame).symm]
      exact hy
    · rename_i hsame
      have hne : s ≠ t := by intro he; subst he; exact hsame (same_refl _)
      have hs' : s ∈ ss := (List.mem_cons.mp hs).resolve_left hne
      exact pick_stack F ss ys hys
        (fun a b ha hb => hone a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)) s hs'

/-- **The values of a `for each` at any depth** (§7.12.13): slot value `xs`
holds `v` worked out for every entity of owned list `o`; what `v` says at
path `q`, read on a stack there, is the value the run finds for its
entity. -/
theorem loop_value (call : Nat → List Value → Except Failure Value) (r : RAggregate) (a : AggVal)
    (hents : AllEnts r a) (hone : OneStack r a) (PW lk : List Value) (o : Nat) (q : List Nat)
    (v item : Expr) (xs : List Value) (l : Nat) (hl : (loopPaths r.lists)[l]? = some (o :: q))
    (hpeel : peelVal (pathFields (r.entity o) q) v = some item)
    (hxs : (r.entities a o).mapM (fun w => eval call (w :: PW) lk v) = .ok xs)
    (s : List Value) (hs : s ∈ stacksOf r a o q) :
    eval call (s ++ PW) lk item = .ok (r.loopValue a l (.list xs) (s.headD .none)) := by
  have hin : PathIn (r.entity o) q := (mem_loopPaths (List.mem_of_getElem? hl)).2
  have hv := peelVal_eq q _ v item hpeel
  subst hv
  let ps := (r.entities a o).map fun w => (w, ([] : List Value))
  have hst : (ps.flatMap fun p => stacks (r.entity o) p.2 p.1 q) = stacksOf r a o q := by
    simp [ps, stacksOf, List.flatMap_map]
  have hmap := nest_map call PW lk item q (r.entity o) ps xs hin
    (by
      intro p hp q' v hv
      simp only [ps, List.mem_map] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      exact hents o w q' v hw hv)
    (by simp only [ps, List.mapM_map]; exact hxs)
  rw [hst] at hmap
  have := pick_stack _ _ _ hmap (hone o q) s hs
  rw [stacksOf_heads] at this
  rw [loopValue_path hl]
  exact this

end Entia.Verify
