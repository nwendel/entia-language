import Entia.Core.LevelSound

/-!
# Levels are sound for whole runs (SPEC.md §7.14.10, PLAN.md E7c)

`levels_safe` (PROVED): when the model checker accepts the level of entity
type `T` and the level `covers` every action, every entity of type `T`, at
any depth, of every aggregate a command produces satisfies the level's
invariants.

The proof follows one action: it runs one branch path (`pathsR`); each
owned list of the aggregate is changed once, as a whole or by one key
(what the front end guarantees, `TopOk`); an entity changed by key gets the
group of changes its chain names (`chgsTop`, `childChgs`), which is a step
of its level (`own_step`), and so on down every depth (`bykey_good`); an
entity in a `for each` gets the loop body (`loop_step`), and so on down
the nested loops (`loop_good`).
-/

namespace Entia.Run
open Entia.Core

/-! ## The level's graph -/

/-- What the front end guarantees about the level `lvl` of `entT`: it is
well formed, its actions are public changes that obey `E0222`, and its
owned lists are those of `entT`. -/
structure LevelOk (lvl : LAggregate) (entT : REntity) : Prop where
  wf : lvl.Wf
  acts : ∀ act ∈ lvl.actions, act.priv = false ∧ act.delete = false ∧ act.Linear lvl
  starts : ∀ l, l < entT.lists.length → lvl.startLines l = tuples (entT.list l).2.starts

/-- A tag state the level reaches (and is well formed in). -/
def LReach (lvl : LAggregate) (t : TState) : Prop :=
  t.Wf lvl ∧ Reachable lvl.lower (t.alpha lvl)

/-- A tag state the level starts in: a constructor's states, and entities
in start states. -/
def TInit (lvl : LAggregate) (t : TState) : Prop :=
  (∃ c ∈ lvl.creates, t.tags = c.start) ∧
  ∀ (l : Nat) (sizes : List Nat), lvl.lists[l]? = some sizes → ∀ x ∈ t.lists l, x ∈ lvl.startLines l

theorem reach_init (lvl : LAggregate) (hw : lvl.Wf) (t : TState) (h : TInit lvl t) :
    LReach lvl t := by
  obtain ⟨⟨c, hc, htags⟩, hlists⟩ := h
  refine ⟨⟨?_, ?_⟩, .init (lower_init lvl c hc t htags hlists)⟩
  · rw [htags]
    obtain ⟨hlen, hrange⟩ := hw.2.2.2.1 c hc
    exact ⟨by simpa using hlen, fun d hd hd' => by simpa using hrange d hd (by simpa using hd')⟩
  · intro l sizes hl x hx
    exact hw.2.2.2.2.2.2 l sizes hl x (hlists l sizes hl x hx)

/-- A body of an action of the level, run from a reached state, reaches. -/
theorem reach_step (lvl : LAggregate) (entT : REntity) (hl : LevelOk lvl entT)
    (act : LAction) (hact : act ∈ lvl.actions) (hguard : act.guard = .lit true)
    (t t' : TState) (ht : LReach lvl t) (pick : Nat → Nat)
    (hbody : TBody t pick lvl.startLines act.body t t') : LReach lvl t' := by
  obtain ⟨hpriv, hdel, hlin⟩ := hl.acts act hact
  have hstep : TStep lvl.startLines act t t' := ⟨by rw [hguard]; rfl, pick, hbody⟩
  refine ⟨?_, .step ht.2 (lower_steps lvl hl.wf act hact hpriv hdel hlin t t' ht.1 hstep)⟩
  exact TBody_wf lvl hl.wf.2.1 t ht.1 pick lvl.startLines (fun l sizes h x hx =>
    hl.wf.2.2.2.2.2.2 l sizes h x hx) act.body t t' hbody (hl.wf.2.2.1 act hact).2 ht.1

/-- A body that is empty or the body of an action of the level whose guard
always holds. -/
def Cov (lvl : LAggregate) (b : List Stmt) : Prop :=
  b = [] ∨ ∃ act ∈ lvl.actions, act.guard = .lit true ∧ act.body = b

theorem reach_cov (lvl : LAggregate) (entT : REntity) (hl : LevelOk lvl entT) (b : List Stmt)
    (hb : Cov lvl b) (t t' : TState) (ht : LReach lvl t) (pick : Nat → Nat)
    (hbody : TBody t pick lvl.startLines b t t') : LReach lvl t' := by
  rcases hb with rfl | ⟨act, hact, hg, rfl⟩
  · cases hbody; exact ht
  · exact reach_step lvl entT hl act hact hg t t' ht pick hbody

/-- `levels_safe`'s last step: an accepted level's invariants hold in every
state it reaches. -/
theorem reach_safe (lvl : LAggregate) (hw : lvl.Wf) (hacc : (check lvl.lower).violations = [])
    (t : TState) (ht : LReach lvl t) : ∀ inv ∈ lvl.invariants, inv.2.evalT t none = true := by
  intro inv hinv
  have hsafe := check_sound _ (lower_wf _ hw) hacc
  have hlow := hsafe _ ht.2 ⟨inv.1, lowerExpr lvl.layout inv.2⟩ (List.mem_map.2 ⟨inv, hinv, rfl⟩)
  simp only at hlow
  rw [lower_expr _ hw inv.2 (hw.2.2.2.2.1 inv hinv) _ ht.1] at hlow
  exact hlow

/-! ## Every entity, at every depth -/

/-- `P` holds for entity `v` of type `ent` and for every entity it owns, at
every depth. -/
inductive Deep (P : REntity → Ent → Prop) : REntity → Ent → Prop where
  | mk (ent : REntity) (v : Ent) : P ent v →
      (∀ l, l < ent.lists.length → ∀ x ∈ v.items (ent.list l).1, Deep P (ent.list l).2 x.toEnt) →
      Deep P ent v

theorem Deep.here {P : REntity → Ent → Prop} {ent : REntity} {v : Ent} (h : Deep P ent v) :
    P ent v := by cases h; assumption

theorem Deep.kids {P : REntity → Ent → Prop} {ent : REntity} {v : Ent} (h : Deep P ent v) :
    ∀ l, l < ent.lists.length → ∀ x ∈ v.items (ent.list l).1, Deep P (ent.list l).2 x.toEnt := by
  cases h; assumption

theorem Deep.mono {P Q : REntity → Ent → Prop} (hpq : ∀ ent v, P ent v → Q ent v) :
    ∀ {ent : REntity} {v : Ent}, Deep P ent v → Deep Q ent v
  | _, _, .mk ent v hp hbelow =>
    .mk ent v (hpq ent v hp) fun l hl x hx => Deep.mono hpq (hbelow l hl x hx)

/-- Every entity type in the tree of `ent` has its owned lists in
different fields. -/
inductive AllOk : REntity → Prop where
  | mk (ent : REntity) : ent.Ok → (∀ l, l < ent.lists.length → AllOk (ent.list l).2) → AllOk ent

theorem AllOk.here {ent : REntity} (h : AllOk ent) : ent.Ok := by cases h; assumption

theorem AllOk.kids {ent : REntity} (h : AllOk ent) :
    ∀ l, l < ent.lists.length → AllOk (ent.list l).2 := by cases h; assumption

section
variable (lvl : LAggregate) (entT : REntity)

/-- What is proved of every entity: it has its fields, and an entity of
type `entT` is in a state its level reaches. -/
def Good (ent : REntity) (v : Ent) : Prop :=
  FieldsOk ent v ∧ (ent = entT → LReach lvl (lv ent v))

/-- A new entity, made by its constructors: it has its fields, and an
entity of type `entT` is in a state its level starts in. -/
def FreshP (ent : REntity) (v : Ent) : Prop :=
  FieldsOk ent v ∧ (ent = entT → TInit lvl (lv ent v))

theorem fresh_good (hw : lvl.Wf) {ent : REntity} {v : Ent} (h : Deep (FreshP lvl entT) ent v) :
    Deep (Good lvl entT) ent v :=
  Deep.mono (fun _ _ hp => ⟨hp.1, fun he => reach_init lvl hw _ (hp.2 he)⟩) h

end

theorem toEnt_toValue (e : Ent) : e.toValue.toEnt = e := rfl

/-! ## `for each` -/

/-- A `for each` over list `l` with body `b` that a body runs, in any
branch. -/
inductive ForEachIn (l : Nat) (b : List EStmt) : List EStmt → Prop where
  | here {body : List EStmt} : EStmt.forEach l b ∈ body → ForEachIn l b body
  | thn {body : List EStmt} {c : LExpr} {thn els : List EStmt} :
      EStmt.ite c thn els ∈ body → ForEachIn l b thn → ForEachIn l b body
  | els {body : List EStmt} {c : LExpr} {thn els : List EStmt} :
      EStmt.ite c thn els ∈ body → ForEachIn l b els → ForEachIn l b body

/-- The front end's guarantees about a loop body, at every depth of nested
loops (`LoopOk`, E0235). -/
inductive LoopsDeep : REntity → List EStmt → Prop where
  | mk (ent : REntity) (body : List EStmt) : (∀ s ∈ body, LoopOk ent s) →
      (∀ l b, ForEachIn l b body → l < ent.lists.length) →
      (∀ l b, ForEachIn l b body → LoopsDeep (ent.list l).2 b) →
      LoopsDeep ent body

/-- What a loop body on entities of type `ent` can be on the level of `T`:
the body itself when they are targets, and the loops below. -/
def loopBodies (T : Name) (ent : REntity) (body : List EStmt) : List (List Stmt) :=
  (if ent.name = T then targetLoop body else []) ++ loopIn T ent body

theorem loopIn_append (T : Name) (ent : REntity) :
    ∀ xs ys : List EStmt, loopIn T ent (xs ++ ys) = loopIn T ent xs ++ loopIn T ent ys
  | [], ys => by simp [loopIn]
  | s :: xs, ys => by
    cases s <;> simp [loopIn, loopIn_append T ent xs ys, List.append_assoc]

theorem loopIn_mem (T : Name) (ent : REntity) (s : EStmt) (body : List EStmt) (hs : s ∈ body) :
    ∀ b ∈ loopIn T ent [s], b ∈ loopIn T ent body := by
  intro b hb
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hs
  rw [loopIn_append, show s :: ys = [s] ++ ys from rfl, loopIn_append]
  simp [hb]

theorem forEachIn_sub (T : Name) (ent : REntity) (l : Nat) (b : List EStmt) :
    ∀ {body : List EStmt}, ForEachIn l b body →
      ∀ x ∈ loopBodies T (ent.list l).2 b, x ∈ loopIn T ent body
  | _, .here h => by
    intro x hx
    apply loopIn_mem T ent _ _ h
    simpa [loopIn, loopBodies] using hx
  | _, .thn h hin => by
    intro x hx
    apply loopIn_mem T ent _ _ h
    simp [loopIn, forEachIn_sub T ent l b hin x hx]
  | _, .els h hin => by
    intro x hx
    apply loopIn_mem T ent _ _ h
    simp [loopIn, forEachIn_sub T ent l b hin x hx]

/-! What a loop body does to the owned lists of the entity it runs on:
each list stays, or is the result of one of its `for each` over it, run
on the list before the step. -/

mutual
theorem execE_len (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) :
    ∀ (s : EStmt) (cur cur' : Ent), execE r ent a args before s cur = .ok cur' →
      cur'.fields.length = cur.fields.length
  | .move _ _ _ _, cur, cur', h => by
    simp only [execE] at h; split at h <;> (cases h; rfl)
  | .set _ _, cur, cur', h => by simp only [execE] at h; cases h; simp
  | .setEach _ _l _, cur, cur', h => by simp only [execE] at h; cases h; simp
  | .ite c thn els, cur, cur', h => by
    simp only [execE] at h
    split at h
    · exact execEs_len r ent a args before thn cur cur' h
    · exact execEs_len r ent a args before els cur cur' h
  | .fail _ _, _, _, h => by simp [execE] at h
  | .add l _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [Ent.setItems]
  | .drop l _ _ _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [Ent.setItems]
  | .atMove l _ _ _ _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [Ent.setItems]
  | .byKey l _ _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [Ent.setItems]
  | .forEach l _, cur, cur', h => by
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ rfl cur cur' h
    simp [Ent.setItems]

theorem execEs_len (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) :
    ∀ (body : List EStmt) (cur cur' : Ent), execEs r ent a args before body cur = .ok cur' →
      cur'.fields.length = cur.fields.length
  | [], cur, cur', h => by simp only [execEs] at h; cases h; rfl
  | s :: rest, cur, cur', h => by
    simp only [execEs] at h
    split at h
    · next mid hm =>
      rw [execEs_len r ent a args before rest mid cur' h, execE_len r ent a args before s cur mid hm]
    · cases h
end

theorem fieldsOk_len {ent : REntity} {e e' : Ent} (h : FieldsOk ent e)
    (hlen : e'.fields.length = e.fields.length) : FieldsOk ent e' := by
  intro l hl; rw [hlen]; exact h l hl

mutual
theorem loop_lists (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) :
    ∀ (s : EStmt) (cur cur' : Ent), LoopOk ent s → FieldsOk ent cur →
      execE r ent a args before s cur = .ok cur' →
      ∀ l, l < ent.lists.length →
        cur'.items (ent.list l).1 = cur.items (ent.list l).1 ∨
        ∃ b, ForEachIn l b [s] ∧
          eachIn (fun v => execEs r (ent.list l).2 a args v b v) (before.items (ent.list l).1) =
            .ok (cur'.items (ent.list l).1)
  | .move d ss tg fill, cur, cur', _, _, h, l, hl => by
    simp only [execE] at h
    split at h <;> (cases h; exact .inl rfl)
  | .set f v, cur, cur', hok, _, h, l, hl => by
    simp only [LoopOk] at hok
    simp only [execE] at h; cases h
    exact .inl (by simp [Ent.items, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm (hok l hl))])
  | .setEach f _l p, cur, cur', hok, _, h, l, hl => by
    simp only [LoopOk] at hok
    simp only [execE] at h; cases h
    exact .inl (by simp [Ent.items, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm (hok l hl))])
  | .ite c thn els, cur, cur', hok, hfo, h, l, hl => by
    simp only [LoopOk] at hok
    simp only [execE] at h
    split at h
    · rcases loop_listsAll r ent hent a args before thn cur cur' (fun s hs => hok.1 s hs) hfo h l hl
        with h1 | ⟨b, hb, he⟩
      · exact .inl h1
      · exact .inr ⟨b, .thn (c := c) (thn := thn) (els := els) (by simp) hb, he⟩
    · rcases loop_listsAll r ent hent a args before els cur cur' (fun s hs => hok.2 s hs) hfo h l hl
        with h1 | ⟨b, hb, he⟩
      · exact .inl h1
      · exact .inr ⟨b, .els (c := c) (thn := thn) (els := els) (by simp) hb, he⟩
  | .fail _ _, _, _, _, _, h, _, _ => by simp [execE] at h
  | .forEach l' b, cur, cur', hok, hfo, h, l, hl => by
    simp only [LoopOk] at hok
    simp only [execE] at h
    split at h
    · cases h
    · next items hitems =>
      cases h
      by_cases hll : l = l'
      · subst hll
        refine .inr ⟨b, .here (by simp), ?_⟩
        rw [items_setItems_self _ _ _ (hfo l hl)]
        exact hitems
      · exact .inl (items_setItems_ne cur _ _ items (list_field_ne ent hent l l' hl hok hll))
  | .add _ _, _, _, hok, _, _, _, _ => by simp [LoopOk] at hok
  | .drop _ _ _ _ _, _, _, hok, _, _, _, _ => by simp [LoopOk] at hok
  | .atMove _ _ _ _ _ _, _, _, hok, _, _, _, _ => by simp [LoopOk] at hok
  | .byKey _ _ _, _, _, hok, _, _, _, _ => by simp [LoopOk] at hok

theorem loop_listsAll (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) :
    ∀ (body : List EStmt) (cur cur' : Ent), (∀ s ∈ body, LoopOk ent s) → FieldsOk ent cur →
      execEs r ent a args before body cur = .ok cur' →
      ∀ l, l < ent.lists.length →
        cur'.items (ent.list l).1 = cur.items (ent.list l).1 ∨
        ∃ b, ForEachIn l b body ∧
          eachIn (fun v => execEs r (ent.list l).2 a args v b v) (before.items (ent.list l).1) =
            .ok (cur'.items (ent.list l).1)
  | [], cur, cur', _, _, h, l, hl => by simp only [execEs] at h; cases h; exact .inl rfl
  | s :: rest, cur, cur', hok, hfo, h, l, hl => by
    simp only [execEs] at h
    split at h
    · next mid hm =>
      have hsub : ∀ {b}, ForEachIn l b rest → ForEachIn l b (s :: rest) := fun {b} hb => by
        cases hb with
        | here h => exact .here (List.mem_cons_of_mem _ h)
        | thn h h' => exact .thn (List.mem_cons_of_mem _ h) h'
        | els h h' => exact .els (List.mem_cons_of_mem _ h) h'
      have hsub1 : ∀ {b}, ForEachIn l b [s] → ForEachIn l b (s :: rest) := fun {b} hb => by
        cases hb with
        | here h => exact .here (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
        | thn h h' => exact .thn (List.mem_cons.2 (.inl (List.mem_singleton.1 h))) h'
        | els h h' => exact .els (List.mem_cons.2 (.inl (List.mem_singleton.1 h))) h'
      have hfm := fieldsOk_len hfo (execE_len r ent a args before s cur mid hm)
      rcases loop_listsAll r ent hent a args before rest mid cur' (fun x hx => hok x (by simp [hx]))
        hfm h l hl with h2 | ⟨b, hb, he⟩
      · rcases loop_lists r ent hent a args before s cur mid (hok s (by simp)) hfo hm l hl
          with h1 | ⟨b, hb, he⟩
        · exact .inl (h2.trans h1)
        · exact .inr ⟨b, hsub1 hb, by rw [h2]; exact he⟩
      · exact .inr ⟨b, hsub hb, he⟩
    · cases h
end

theorem eachIn_mem (run : Ent → Except Failure Ent) :
    ∀ (items out : List Value), eachIn run items = .ok out →
      ∀ y ∈ out, ∃ x ∈ items, run x.toEnt = .ok y.toEnt
  | [], out, h => by simp only [eachIn] at h; cases h; simp
  | v :: rest, out, h => by
    simp only [eachIn] at h
    split at h
    · cases h
    · next e he =>
      split at h
      · cases h
      · next done hd =>
        cases h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨v, by simp, by rw [he]; rfl⟩
        · obtain ⟨x, hx, hr⟩ := eachIn_mem run rest done hd y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

section
variable (lvl : LAggregate) (entT : REntity) (hl : LevelOk lvl entT)
  (r : RAggregate) (a : AggVal) (args : List Value)

include hl in
/-- `loop_good`: a loop body keeps every entity it runs on, and every
entity below it, good. -/
theorem loop_good {ent : REntity} {body : List EStmt} (hd : LoopsDeep ent body) :
    AllOk ent → (∀ x ∈ loopBodies entT.name ent body, Cov lvl x) →
    ∀ v v', Deep (Good lvl entT) ent v → execEs r ent a args v body v = .ok v' →
      Deep (Good lvl entT) ent v' := by
  induction hd with
  | mk ent body hok hlt hdeep ih =>
    intro hall hcov v v' hv h
    have hent := hall.here
    have hfo := hv.here.1
    have hfo' := fieldsOk_len hfo (execEs_len r ent a args v body v v' h)
    refine .mk ent v' ⟨hfo', ?_⟩ ?_
    · intro he
      subst ent
      obtain ⟨b0, hb0, htb⟩ := loop_step r entT hent a args v v' body hok hfo h (fun _ => 0)
        lvl.startLines
      exact reach_cov lvl entT hl b0 (hcov b0 (by simp [loopBodies, hb0])) _ _ (hv.here.2 rfl)
        _ htb
    · intro l hl' y hy
      rcases loop_listsAll r ent hent a args v body v v' hok hfo h l hl' with h1 | ⟨b, hb, he⟩
      · rw [h1] at hy; exact hv.kids l hl' y hy
      · obtain ⟨x, hx, hrun⟩ := eachIn_mem _ _ _ he y hy
        exact ih l b hb (hall.kids l hl')
          (fun z hz => hcov z (by
            simp only [loopBodies, List.mem_append]; exact .inr (forEachIn_sub _ ent l b hb z hz)))
          x.toEnt y.toEnt (hv.kids l hl' x hx) hrun

end

/-! ## Changes by identity -/

/-- A group of changes by identity run on one entity, as its owner runs
them: an own move needs the entity in a source state. -/
def execChg (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value) (before : Ent) :
    Chg → Ent → Except Failure Ent
  | .own d ss t fill, cur =>
    if ss.contains (stateOf before.dims d) then
      .ok { cur with dims := setDim cur.dims ent.dims before.dims args noPick d t fill }
    else .error default
  | .inner c, cur => execE r ent a args before c cur

def execChgs (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value) (before : Ent) :
    List Chg → Ent → Except Failure Ent
  | [], cur => .ok cur
  | c :: cs, cur =>
    match execChg r ent a args before c cur with
    | .ok next => execChgs r ent a args before cs next
    | .error f => .error f

/-- The owned list a change of an entity's own lists changes. -/
def EStmt.listIdx : EStmt → Option Nat
  | .add l _ => some l
  | .drop l _ _ _ _ => some l
  | .atMove l _ _ _ _ _ => some l
  | .byKey l _ _ => some l
  | .forEach l _ => some l
  | _ => none

/-- How a change touches owned list `l`: not at all (`none`), by key
parameter `k` (`some (some k)`), or as a whole (`some none`). -/
def Chg.on (l : Nat) : Chg → Option (Option Nat)
  | .inner (.atMove l' k _ _ _ _) => if l' = l then some (some k) else none
  | .inner (.byKey l' k _) => if l' = l then some (some k) else none
  | .inner (.add l' _) => if l' = l then some none else none
  | .inner (.drop l' _ _ _ _) => if l' = l then some none else none
  | .inner (.forEach l' _) => if l' = l then some none else none
  | _ => none

def Chg.keyOf : Chg → Option (Nat × Nat)
  | .inner c => c.keyOf
  | .own _ _ _ _ => none

/-- A change that sets nothing but what it names. -/
def Frame (ent : REntity) : Chg → Prop
  | .own _ _ _ _ => True
  | .inner (.set f _) => ent.Plain f
  | .inner c => ∃ l, c.listIdx = some l ∧ l < ent.lists.length

/-- `E0222`, `E0234` on one owned list: every change of it is by one key,
or one change replaces it as a whole. -/
def Lin (cs : List Chg) (l : Nat) : Prop :=
  (∃ k, ∀ c ∈ cs, c.on l = none ∨ c.on l = some (some k)) ∨
  ∃ c0, cs.filter (fun c => (c.on l).isSome) = [c0]

/-- A change by identity of an entity, as `OwnOk`. -/
def OwnOkC (ent : REntity) (args : List Value) : Chg → Prop
  | .own _ _ _ _ => True
  | .inner c => OwnOk ent args c

theorem ownOkC_frame (ent : REntity) (args : List Value) : ∀ c, OwnOkC ent args c → Frame ent c
  | .own _ _ _ _, _ => trivial
  | .inner (.set _ _), h => h
  | .inner (.add l _), h => ⟨l, rfl, h.1⟩
  | .inner (.drop l _ _ _ _), h => ⟨l, rfl, h⟩
  | .inner (.atMove l _ _ _ _ _), h => ⟨l, rfl, h⟩
  | .inner (.byKey l _ _), h => ⟨l, rfl, h.1⟩
  | .inner (.move _ _ _ _), h => by simp [OwnOkC, OwnOk] at h
  | .inner (.ite _ _ _), h => by simp [OwnOkC, OwnOk] at h
  | .inner (.fail _ _), h => by simp [OwnOkC, OwnOk] at h
  | .inner (.forEach _ _), h => by simp [OwnOkC, OwnOk] at h

theorem execChg_len (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) : ∀ (c : Chg) (cur cur' : Ent), execChg r ent a args before c cur = .ok cur' →
      cur'.fields.length = cur.fields.length
  | .own _ _ _ _, cur, cur', h => by
    simp only [execChg] at h; split at h
    · cases h; rfl
    · cases h
  | .inner c, cur, cur', h => execE_len r ent a args before c cur cur' h

theorem execChgs_len (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) : ∀ (cs : List Chg) (cur cur' : Ent),
      execChgs r ent a args before cs cur = .ok cur' → cur'.fields.length = cur.fields.length
  | [], cur, cur', h => by simp only [execChgs] at h; cases h; rfl
  | c :: cs, cur, cur', h => by
    simp only [execChgs] at h
    split at h
    · next mid hm =>
      rw [execChgs_len r ent a args before cs mid cur' h, execChg_len r ent a args before c cur mid hm]
    · cases h

theorem execChgs_append (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (before : Ent) : ∀ (xs ys : List Chg) (c c' c'' : Ent),
      execChgs r ent a args before xs c = .ok c' → execChgs r ent a args before ys c' = .ok c'' →
      execChgs r ent a args before (xs ++ ys) c = .ok c''
  | [], ys, c, c', c'', h1, h2 => by simp only [execChgs] at h1; cases h1; exact h2
  | x :: xs, ys, c, c', c'', h1, h2 => by
    simp only [execChgs, List.cons_append] at h1 ⊢
    split at h1
    · next mid hm => (try rw [hm]); exact execChgs_append r ent a args before xs ys mid c' c'' h1 h2
    · cases h1

theorem listField_of_idx (ent : REntity) :
    ∀ (c : EStmt) (l : Nat), c.listIdx = some l → c.listField ent = some (ent.list l).1
  | .add _ _, _, h | .drop _ _ _ _ _, _, h | .atMove _ _ _ _ _ _, _, h | .byKey _ _ _, _, h
  | .forEach _ _, _, h => by simp only [EStmt.listIdx, Option.some.injEq] at h; subst h; rfl
  | .move _ _ _ _, _, h | .set _ _, _, h | .ite _ _ _, _, h | .fail _ _, _, h => by
    simp [EStmt.listIdx] at h

theorem on_none_ne : ∀ (c : EStmt) (l l' : Nat), c.listIdx = some l' →
    (Chg.inner c).on l = none → l' ≠ l
  | .add _ _, _, _, h, hn | .drop _ _ _ _ _, _, _, h, hn | .atMove _ _ _ _ _ _, _, _, h, hn
  | .byKey _ _ _, _, _, h, hn | .forEach _ _, _, _, h, hn => by
    simp only [EStmt.listIdx, Option.some.injEq] at h; subst h
    intro he; subst he; simp [Chg.on] at hn
  | .move _ _ _ _, _, _, h, _ | .set _ _, _, _, h, _ | .ite _ _ _, _, _, h, _
  | .fail _ _, _, _, h, _ => by simp [EStmt.listIdx] at h

/-- A change that does not touch list `l` keeps it. -/
theorem chg_frame (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) (l : Nat) (hl : l < ent.lists.length) :
    ∀ (c : Chg) (cur cur' : Ent), Frame ent c → c.on l = none →
      execChg r ent a args before c cur = .ok cur' →
      cur'.items (ent.list l).1 = cur.items (ent.list l).1
  | .own _ _ _ _, cur, cur', _, _, h => by
    simp only [execChg] at h; split at h
    · cases h; rfl
    · cases h
  | .inner (.set f v), cur, cur', hf, _, h => by
    simp only [execChg, execE] at h; cases h
    simp [Ent.items, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm (hf l hl))]
  | .inner (.move _ _ _ _), _, _, hf, _, _ => by
    obtain ⟨_, h, _⟩ := hf; simp [EStmt.listIdx] at h
  | .inner (.ite _ _ _), _, _, hf, _, _ => by
    obtain ⟨_, h, _⟩ := hf; simp [EStmt.listIdx] at h
  | .inner (.fail _ _), _, _, hf, _, _ => by
    obtain ⟨_, h, _⟩ := hf; simp [EStmt.listIdx] at h
  | .inner (.add l2 p), cur, cur', hf, hn, h
  | .inner (.drop l2 p _ _ _), cur, cur', hf, hn, h
  | .inner (.atMove l2 p _ _ _ _), cur, cur', hf, hn, h
  | .inner (.byKey l2 p _), cur, cur', hf, hn, h
  | .inner (.forEach l2 p), cur, cur', hf, hn, h => by
    obtain ⟨l', hidx, hl'⟩ := hf
    have hne := on_none_ne _ l l' hidx hn
    obtain ⟨items, rfl⟩ := execE_lists r ent a args before _ _ (listField_of_idx ent _ l' hidx)
      cur cur' h
    exact items_setItems_ne cur _ _ items (list_field_ne ent hent l l' hl hl' (Ne.symm hne))

theorem chgs_frame (r : RAggregate) (ent : REntity) (hent : ent.Ok) (a : AggVal)
    (args : List Value) (before : Ent) (l : Nat) (hl : l < ent.lists.length) :
    ∀ (cs : List Chg) (cur cur' : Ent), (∀ c ∈ cs, Frame ent c) → (∀ c ∈ cs, c.on l = none) →
      execChgs r ent a args before cs cur = .ok cur' →
      cur'.items (ent.list l).1 = cur.items (ent.list l).1
  | [], cur, cur', _, _, h => by simp only [execChgs] at h; cases h; rfl
  | c :: cs, cur, cur', hf, hn, h => by
    simp only [execChgs] at h
    split at h
    · next mid hm =>
      rw [chgs_frame r ent hent a args before l hl cs mid cur' (fun x hx => hf x (by simp [hx]))
        (fun x hx => hn x (by simp [hx])) h,
        chg_frame r ent hent a args before l hl c cur mid (hf c (by simp)) (hn c (by simp)) hm]
    · cases h

theorem childChgs_none (l k : Nat) (c : Chg) (cs : List Chg) (h : c.on l = none) :
    childChgs l k (c :: cs) = childChgs l k cs := by
  rcases c with _ | c
  · rfl
  · cases c <;> simp_all [Chg.on, childChgs]

theorem on_keyed (l k : Nat) : ∀ c : Chg, c.on l = some (some k) →
    (∃ d ss t fill, c = .inner (.atMove l k d ss t fill) ∧
      childChgs l k [c] = [.own d ss t fill]) ∨
    ∃ c', c = .inner (.byKey l k c') ∧ childChgs l k [c] = [.inner c']
  | .own _ _ _ _, h => by simp [Chg.on] at h
  | .inner (.atMove l' k' d ss t fill), h => by
    simp only [Chg.on] at h; split at h
    · next he => cases h; subst he; exact .inl ⟨d, ss, t, fill, rfl, by simp [childChgs]⟩
    · cases h
  | .inner (.byKey l' k' c'), h => by
    simp only [Chg.on] at h; split at h
    · next he => cases h; subst he; exact .inr ⟨c', rfl, by simp [childChgs]⟩
    · cases h
  | .inner (.add _ _), h | .inner (.drop _ _ _ _ _), h | .inner (.forEach _ _), h => by
    simp only [Chg.on] at h; split at h <;> cases h
  | .inner (.move _ _ _ _), h | .inner (.set _ _), h | .inner (.ite _ _ _), h
  | .inner (.fail _ _), h => by simp [Chg.on] at h

theorem childChgs_cons (l k : Nat) (c : Chg) (cs : List Chg) :
    childChgs l k (c :: cs) = childChgs l k [c] ++ childChgs l k cs := by
  rcases c with _ | c
  · rfl
  · cases c <;> simp [childChgs]

section
variable (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)

theorem keyed_step (X : Ent) (l k : Nat) (c : Chg) (hc : c.on l = some (some k)) (cur mid : Ent)
    (h : execChg r ent a args X c cur = .ok mid) :
    ∃ i e1, findKey (ent.list l).2 (X.items (ent.list l).1) (arg args k) = some i ∧
      execChgs r (ent.list l).2 a args ((X.items (ent.list l).1).getD i .none).toEnt
        (childChgs l k [c]) ((cur.items (ent.list l).1).getD i .none).toEnt = .ok e1 ∧
      mid = cur.setItems (ent.list l).1 ((cur.items (ent.list l).1).set i e1.toValue) := by
  rcases on_keyed l k c hc with ⟨d, ss, t, fill, rfl, hch⟩ | ⟨c', rfl, hch⟩
  · simp only [execChg, execE] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · next hcond =>
        cases h
        refine ⟨i, _, hfind, ?_, rfl⟩
        rw [hch]
        simp only [List.getD_eq_getElem?_getD, List.contains_iff_mem] at hcond
        simp [execChgs, execChg, List.getD_eq_getElem?_getD, hcond]
      · cases h
  · simp only [execChg, execE] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
      · next e2 he2 =>
        cases h
        refine ⟨i, e2, hfind, ?_, rfl⟩
        rw [hch]
        simp only [execChgs, execChg, he2]

/-- The changes of one list by one key change the entity at that key's
position by the changes its chain names (`childChgs`), and nothing else. -/
theorem chgs_keyed (hent : ent.Ok) (l : Nat) (hl : l < ent.lists.length) (k : Nat) (X : Ent) :
    ∀ (cs : List Chg) (cur cur' : Ent), (∀ c ∈ cs, Frame ent c) →
      (∀ c ∈ cs, c.on l = none ∨ c.on l = some (some k)) → FieldsOk ent cur →
      (cur.items (ent.list l).1).length = (X.items (ent.list l).1).length →
      execChgs r ent a args X cs cur = .ok cur' →
      (cur'.items (ent.list l).1 = cur.items (ent.list l).1 ∧ childChgs l k cs = []) ∨
      ∃ i Y', findKey (ent.list l).2 (X.items (ent.list l).1) (arg args k) = some i ∧
        execChgs r (ent.list l).2 a args ((X.items (ent.list l).1).getD i .none).toEnt
          (childChgs l k cs) ((cur.items (ent.list l).1).getD i .none).toEnt = .ok Y' ∧
        cur'.items (ent.list l).1 = (cur.items (ent.list l).1).set i Y'.toValue
  | [], cur, cur', _, _, _, _, h => by
    simp only [execChgs] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | c :: cs, cur, cur', hf, hon, hfo, hlen, h => by
    simp only [execChgs] at h
    split at h
    · next mid hm =>
      have hfm := fieldsOk_len hfo (execChg_len r ent a args X c cur mid hm)
      have hf' : ∀ x ∈ cs, Frame ent x := fun x hx => hf x (by simp [hx])
      have hon' : ∀ x ∈ cs, x.on l = none ∨ x.on l = some (some k) := fun x hx => hon x (by simp [hx])
      rcases hon c (by simp) with hn | hk
      · have hmid := chg_frame r ent hent a args X l hl c cur mid (hf c (by simp)) hn hm
        rw [childChgs_none l k c cs hn]
        rcases chgs_keyed hent l hl k X cs mid cur' hf' hon' hfm (by rw [hmid]; exact hlen) h with
          ⟨h1, h2⟩ | ⟨i, Y', hfind, hrun, hset⟩
        · exact .inl ⟨h1.trans hmid, h2⟩
        · rw [hmid] at hrun hset
          exact .inr ⟨i, Y', hfind, hrun, hset⟩
      · obtain ⟨i, e1, hfind, he1, rfl⟩ := keyed_step r ent a args X l k c hk cur mid hm
        have hi : i < (cur.items (ent.list l).1).length := by
          rw [hlen]; exact findKey_lt _ _ _ _ hfind
        have hmi : (cur.setItems (ent.list l).1 ((cur.items (ent.list l).1).set i e1.toValue)).items
            (ent.list l).1 = (cur.items (ent.list l).1).set i e1.toValue :=
          items_setItems_self _ _ _ (hfo l hl)
        rw [childChgs_cons]
        rcases chgs_keyed hent l hl k X cs _ cur' hf' hon' hfm (by rw [hmi]; simpa using hlen) h with
          ⟨h1, h2⟩ | ⟨i', Y', hfind', hrun, hset⟩
        · refine .inr ⟨i, e1, hfind, ?_, by rw [h1, hmi]⟩
          rw [h2, List.append_nil]; exact he1
        · rw [hfind] at hfind'; cases hfind'
          rw [hmi] at hrun hset
          have hget : ((cur.items (ent.list l).1).set i e1.toValue).getD i Value.none = e1.toValue := by
            simp [List.getD_eq_getElem?_getD, hi]
          rw [hget, toEnt_toValue] at hrun
          refine .inr ⟨i, Y', hfind, ?_, by rw [hset, List.set_set]⟩
          exact execChgs_append r _ a args _ _ _ _ _ _ he1 hrun
    · cases h


/-- A list replaced as a whole by one change: it is what that change made
of it. -/
theorem chgs_whole (hent : ent.Ok) (l : Nat) (hl : l < ent.lists.length) (X : Ent) :
    ∀ (cs : List Chg) (cur cur' : Ent), (∀ c ∈ cs, Frame ent c) → FieldsOk ent cur →
      execChgs r ent a args X cs cur = .ok cur' →
      ∀ c0, cs.filter (fun c => (c.on l).isSome) = [c0] →
      ∃ cur1 cur2, execChg r ent a args X c0 cur1 = .ok cur2 ∧ FieldsOk ent cur1 ∧
        cur'.items (ent.list l).1 = cur2.items (ent.list l).1
  | [], _, _, _, _, _, c0, h0 => by simp at h0
  | c :: cs, cur, cur', hf, hfo, h, c0, h0 => by
    simp only [execChgs] at h
    split at h
    · next mid hm =>
      have hf' : ∀ x ∈ cs, Frame ent x := fun x hx => hf x (by simp [hx])
      by_cases hs : (c.on l).isSome = true
      · rw [List.filter_cons_of_pos (p := fun c => (Chg.on l c).isSome) hs] at h0
        simp only [List.cons.injEq] at h0
        obtain ⟨rfl, hnil⟩ := h0
        have hnone : ∀ x ∈ cs, x.on l = none := by
          intro x hx
          have := List.filter_eq_nil_iff.1 hnil x hx
          simpa [Option.isSome_iff_ne_none] using this
        exact ⟨cur, mid, hm, hfo, chgs_frame r ent hent a args X l hl cs mid cur' hf' hnone h⟩
      · rw [List.filter_cons_of_neg (p := fun c => (Chg.on l c).isSome) hs] at h0
        exact chgs_whole hent l hl X cs mid cur' hf'
          (fieldsOk_len hfo (execChg_len r ent a args X c cur mid hm)) h c0 h0
    · cases h

/-- What a change of a whole list leaves in it: entities it had, a new
entity, or entities a `for each` body ran on. -/
theorem whole_effect (l : Nat) (hl : l < ent.lists.length) (X : Ent) (c0 : Chg)
    (hon : c0.on l = some none) (cur1 cur2 : Ent) (hfo : FieldsOk ent cur1)
    (h : execChg r ent a args X c0 cur1 = .ok cur2) :
    ∀ y ∈ cur2.items (ent.list l).1, y ∈ X.items (ent.list l).1 ∨
      (∃ p, c0 = .inner (.add l p) ∧ y = arg args p) ∨
      (∃ b, c0 = .inner (.forEach l b) ∧ ∃ x ∈ X.items (ent.list l).1,
        execEs r (ent.list l).2 a args x.toEnt b x.toEnt = .ok y.toEnt) := by
  intro y hy
  rcases c0 with _ | c0
  · simp [Chg.on] at hon
  cases c0 with
  | add l' p =>
    simp only [Chg.on] at hon; split at hon
    · next he =>
      subst he
      simp only [execChg, execE] at h
      split at h
      · cases h
      · cases h
        rw [items_setItems_self _ _ _ (hfo _ hl)] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact .inl hy
        · exact .inr (.inl ⟨p, rfl, List.mem_singleton.1 hy⟩)
    · cases hon
  | drop l' k g del rules =>
    simp only [Chg.on] at hon; split at hon
    · next he =>
      subst he
      simp only [execChg, execE] at h
      split at h
      · cases h
      · split at h
        · cases h
          rw [items_setItems_self _ _ _ (hfo _ hl)] at hy
          exact .inl (List.mem_of_mem_eraseIdx hy)
        · cases h
    · cases hon
  | forEach l' b =>
    simp only [Chg.on] at hon; split at hon
    · next he =>
      subst he
      simp only [execChg, execE] at h
      split at h
      · cases h
      · next items hitems =>
        cases h
        rw [items_setItems_self _ _ _ (hfo _ hl)] at hy
        exact .inr (.inr ⟨b, rfl, eachIn_mem _ _ _ hitems y hy⟩)
    · cases hon
  | atMove l' _ _ _ _ _ | byKey l' _ _ =>
    simp only [Chg.on] at hon; split at hon <;> cases hon
  | move _ _ _ _ | set _ _ | setEach _ _ _ | ite _ _ _ | fail _ _ => simp [Chg.on] at hon

theorem ownBody_cons (c : Chg) (cs : List Chg) : ownBody (c :: cs) = ownBody [c] ++ ownBody cs := by
  rcases c with _ | c <;> simp [ownBody]

/-- One change by identity of a target, as a step of its level. -/
theorem chg_step (hent : ent.Ok) (before cur cur' : Ent) (c : Chg) (hok : OwnOkC ent args c)
    (hfo : FieldsOk ent cur) (pick : Nat → Nat) (dims : Nat → List (List Nat))
    (hdims : ∀ l, l < ent.lists.length → dims l = tuples (ent.list l).2.starts)
    (hpick : ∀ l k, c.keyOf = some (l, k) → pick l = keyPos ent before args l k)
    (h : execChg r ent a args before c cur = .ok cur') :
    FieldsOk ent cur' ∧ TBody (lv ent before) pick dims (ownBody [c]) (lv ent cur) (lv ent cur') := by
  rcases c with ⟨d, ss, t, fill⟩ | c
  · simp only [execChg] at h
    split at h
    · next hc =>
      cases h
      refine ⟨fun l hl => by simpa using hfo l hl, ?_⟩
      have hlv : lv ent { cur with dims := setDim cur.dims ent.dims before.dims args noPick d t fill } =
          (lv ent cur).setTag d t := by
        simp only [lv, TState.setTag, tagsOf_setDim]; rfl
      rw [hlv]
      refine .cons _ _ _ _ _ (TStmt.move ⟨d, ss, t⟩ _ ?_) (.nil _)
      simp only [lv]
      rw [← stateOf_eq]; exact hc
    · cases h
  · have := own_step r ent hent a args before cur cur' c hok hfo pick dims hdims hpick h
    simpa [ownBody] using this

theorem chgs_step (hent : ent.Ok) (before : Ent) (pick : Nat → Nat) (dims : Nat → List (List Nat))
    (hdims : ∀ l, l < ent.lists.length → dims l = tuples (ent.list l).2.starts) :
    ∀ (cs : List Chg) (cur cur' : Ent), (∀ c ∈ cs, OwnOkC ent args c) → FieldsOk ent cur →
      (∀ c ∈ cs, ∀ l k, c.keyOf = some (l, k) → pick l = keyPos ent before args l k) →
      execChgs r ent a args before cs cur = .ok cur' →
      FieldsOk ent cur' ∧ TBody (lv ent before) pick dims (ownBody cs) (lv ent cur) (lv ent cur')
  | [], cur, cur', _, hfo, _, h => by
    simp only [execChgs] at h; cases h; exact ⟨hfo, .nil _⟩
  | c :: cs, cur, cur', hok, hfo, hpick, h => by
    simp only [execChgs] at h
    split at h
    · next mid hm =>
      obtain ⟨hfm, h1⟩ := chg_step r ent a args hent before cur mid c (hok c (by simp)) hfo pick dims
        hdims (hpick c (by simp)) hm
      obtain ⟨hf', h2⟩ := chgs_step hent before pick dims hdims cs mid cur'
        (fun x hx => hok x (by simp [hx])) hfm (fun x hx => hpick x (by simp [hx])) h
      rw [ownBody_cons]
      exact ⟨hf', TBody.ofAppend h1 h2⟩
    · cases h

end

/-! ## Every depth of changes by identity -/

/-- What the front end guarantees about the changes by identity of one
entity: each is a change `OwnOk` allows; one key parameter per list
(`E0234`); one way of changing each list (`E0222`); appended entities are
new. -/
structure Hyps (lvl : LAggregate) (entT : REntity) (args : List Value) (ent : REntity)
    (cs : List Chg) : Prop where
  ok : ∀ c ∈ cs, OwnOkC ent args c
  key : ∃ key : Nat → Nat, ∀ c ∈ cs, ∀ l k, c.keyOf = some (l, k) → k = key l
  lin : ∀ l, l < ent.lists.length → Lin cs l
  fresh : ∀ l p, Chg.inner (.add l p) ∈ cs → Deep (FreshP lvl entT) (ent.list l).2 (arg args p).toEnt

/-- `Hyps` for the entity and every entity below it that the changes reach. -/
def DeepHyps (lvl : LAggregate) (entT : REntity) (args : List Value) (ent : REntity)
    (cs : List Chg) : Prop :=
  ∀ D, Hyps lvl entT args (entAt ent D) (chgsFrom cs D)

/-- What `covers` gives: the group of changes of every target the changes
reach is a step of the level. -/
def DeepCov (lvl : LAggregate) (entT : REntity) (ent : REntity) (cs : List Chg) : Prop :=
  ∀ D, entAt ent D = entT → Cov lvl (ownBody (chgsFrom cs D))

section
variable (lvl : LAggregate) (entT : REntity) (hl : LevelOk lvl entT)
  (r : RAggregate) (a : AggVal) (args : List Value)

include hl in
/-- The entities of the owned lists of an entity stay good through its
changes, given that the changes of each of them by identity keep it good. -/
theorem kids_good (ent : REntity) (hent : ent.Ok) (X X' : Ent) (cs : List Chg)
    (hX : ∀ l, l < ent.lists.length → ∀ x ∈ X.items (ent.list l).1,
      Deep (Good lvl entT) (ent.list l).2 x.toEnt)
    (hfo : FieldsOk ent X) (hframe : ∀ c ∈ cs, Frame ent c)
    (hlin : ∀ l, l < ent.lists.length → Lin cs l)
    (hfresh : ∀ l p, Chg.inner (.add l p) ∈ cs →
      Deep (FreshP lvl entT) (ent.list l).2 (arg args p).toEnt)
    (hloop : ∀ l b, Chg.inner (.forEach l b) ∈ cs → LoopsDeep (ent.list l).2 b ∧
      AllOk (ent.list l).2 ∧ ∀ x ∈ loopBodies entT.name (ent.list l).2 b, Cov lvl x)
    (hIH : ∀ l, l < ent.lists.length → ∀ k, ∀ x ∈ X.items (ent.list l).1, ∀ Y',
      execChgs r (ent.list l).2 a args x.toEnt (childChgs l k cs) x.toEnt = .ok Y' →
      Deep (Good lvl entT) (ent.list l).2 Y')
    (h : execChgs r ent a args X cs X = .ok X') :
    ∀ l, l < ent.lists.length → ∀ y ∈ X'.items (ent.list l).1,
      Deep (Good lvl entT) (ent.list l).2 y.toEnt := by
  intro l hl' y hy
  have hcls : (∃ k, ∀ c ∈ cs, c.on l = none ∨ c.on l = some (some k)) ∨
      ∃ c0, cs.filter (fun c => (c.on l).isSome) = [c0] ∧ c0.on l = some none := by
    rcases hlin l hl' with hk | ⟨c0, hc0⟩
    · exact .inl hk
    · have hin : c0 ∈ cs.filter (fun c => (c.on l).isSome) := by rw [hc0]; simp
      have hsome : (c0.on l).isSome = true := (List.mem_filter.1 hin).2
      rcases hon : c0.on l with _ | (_ | k)
      · simp [hon] at hsome
      · exact .inr ⟨c0, hc0, hon⟩
      · refine .inl ⟨k, fun c hc => ?_⟩
        by_cases hs : (c.on l).isSome = true
        · have : c ∈ cs.filter (fun c => (c.on l).isSome) := List.mem_filter.2 ⟨hc, hs⟩
          rw [hc0, List.mem_singleton] at this
          subst this; exact .inr hon
        · exact .inl (by simpa [Option.isSome_iff_ne_none] using hs)
  rcases hcls with ⟨k, hk⟩ | ⟨c0, hc0, hon⟩
  · rcases chgs_keyed r ent a args hent l hl' k X cs X X' hframe hk hfo rfl h with
      ⟨h1, -⟩ | ⟨i, Y', hfind, hrun, hset⟩
    · rw [h1] at hy; exact hX l hl' y hy
    · rw [hset] at hy
      have hi := findKey_lt _ _ _ _ hfind
      have hxmem : (X.items (ent.list l).1).getD i .none ∈ X.items (ent.list l).1 := by
        simp [List.getD_eq_getElem?_getD, hi]
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact hX l hl' y hy
      · exact hIH l hl' k _ hxmem Y' hrun
  · obtain ⟨cur1, cur2, h0, hfo1, heq⟩ := chgs_whole r ent a args hent l hl' X cs X X' hframe hfo h
      c0 hc0
    have hin : c0 ∈ cs.filter (fun c => (c.on l).isSome) := by rw [hc0]; simp
    have hmem : c0 ∈ cs := (List.mem_filter.1 hin).1
    rw [heq] at hy
    rcases whole_effect r ent a args l hl' X c0 hon cur1 cur2 hfo1 h0 y hy with
      hy | ⟨p, rfl, rfl⟩ | ⟨b, rfl, x, hx, hrun⟩
    · exact hX l hl' y hy
    · exact fresh_good lvl entT hl.wf (hfresh l p hmem)
    · obtain ⟨hd, hall, hcov⟩ := hloop l b hmem
      exact loop_good lvl entT hl r a args hd hall hcov x.toEnt y.toEnt (hX l hl' x hx) hrun

include hl in
/-- `bykey_good`: changes by identity keep the entity they run on, and
every entity below it, good. -/
theorem bykey_good {ent : REntity} {X : Ent} (hX : Deep (Good lvl entT) ent X) :
    AllOk ent → ∀ cs X', DeepHyps lvl entT args ent cs → DeepCov lvl entT ent cs →
      execChgs r ent a args X cs X = .ok X' → Deep (Good lvl entT) ent X' := by
  induction hX with
  | mk ent X hp hkids ih =>
    intro hall cs X' hh hc h
    have H : Hyps lvl entT args ent cs := hh []
    have hent := hall.here
    have hfo' := fieldsOk_len hp.1 (execChgs_len r ent a args X cs X X' h)
    refine .mk ent X' ⟨hfo', ?_⟩ ?_
    · intro he
      subst ent
      obtain ⟨key, hkey⟩ := H.key
      obtain ⟨-, htb⟩ := chgs_step r entT a args hent X (fun l => keyPos entT X args l (key l))
        lvl.startLines (fun l hl' => hl.starts l hl') cs X X' H.ok hp.1
        (fun c hc l k hck => by rw [hkey c hc l k hck]) h
      exact reach_cov lvl entT hl _ (hc [] rfl) _ _ (hp.2 rfl) _ htb
    · exact kids_good lvl entT hl r a args ent hent X X' cs hkids hp.1
        (fun c hc => ownOkC_frame _ _ c (H.ok c hc)) H.lin H.fresh
        (fun l b hb => absurd (H.ok _ hb) (by simp [OwnOkC, OwnOk]))
        (fun l hl' k x hx Y' hrun => ih l hl' x hx (hall.kids l hl') (childChgs l k cs) Y'
          (fun D => hh ((l, k) :: D)) (fun D he => hc ((l, k) :: D) he) hrun) h

end

/-! ## The aggregate, as the owner of its lists -/

/-- The aggregate's owned lists, as an entity that owns them. -/
def RAggregate.asEnt (r : RAggregate) : REntity := { lists := r.lists }

def AggVal.asEnt (a : AggVal) : Ent := { fields := a.fields, dims := a.dims }

@[simp] theorem asEnt_entity (r : RAggregate) (l : Nat) : (r.asEnt.list l).2 = r.entity l := rfl

theorem asEnt_lists (r : RAggregate) : r.asEnt.lists = r.lists := rfl

theorem asEnt_items (r : RAggregate) (cur : AggVal) (X : Ent) (hx : X.fields = cur.fields) (l : Nat)
    (hl : l < r.lists.length) : X.items (r.asEnt.list l).1 = r.entities cur l := by
  simp [RAggregate.entities, REntity.list, RAggregate.asEnt, Ent.items, hx,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem asEnt_ok (r : RAggregate) (hr : r.Ok) : r.asEnt.Ok := by
  simp only [REntity.Ok, RAggregate.asEnt, List.Nodup]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.getElem_map] at heq
  have hi' : i < r.lists.length := by simpa using hi
  have hj' : j < r.lists.length := by simpa using hj
  exact absurd (hr i j _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj') heq)
    (Nat.ne_of_lt hij)

theorem asEnt_fieldsOk (r : RAggregate) (cur : AggVal) (hin : FieldsIn r cur) (X : Ent)
    (hx : X.fields.length = cur.fields.length) : FieldsOk r.asEnt X := by
  intro l hl
  rw [hx]
  have hl' : l < r.lists.length := hl
  have := hin l _ (List.getElem?_eq_getElem hl')
  simpa [REntity.list, RAggregate.asEnt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
    using this

/-- The lists of an aggregate as they are in the entity that stands for it. -/
def Rel (r : RAggregate) (cur : AggVal) (X : Ent) : Prop :=
  ∀ l, l < r.lists.length → X.items (r.asEnt.list l).1 = r.entities cur l

theorem rel_setList (r : RAggregate) (hr : r.Ok) (cur : AggVal) (X : Ent) (hin : FieldsIn r cur)
    (hfo : FieldsOk r.asEnt X) (hrel : Rel r cur X) (l : Nat) (hl : l < r.lists.length)
    (items : List Value) :
    Rel r (r.setList cur l items) (X.setItems (r.asEnt.list l).1 items) := by
  intro l' hl'
  rw [entities_setList r hr cur hin l _ (List.getElem?_eq_getElem hl) items l']
  by_cases he : l' = l
  · subst he; simp [items_setItems_self _ _ _ (hfo l' hl')]
  · simp only [he, if_false]
    rw [items_setItems_ne _ _ _ _ (list_field_ne r.asEnt (asEnt_ok r hr) l' l hl' hl he)]
    exact hrel l' hl'

/-- The changes of an aggregate's owned lists in a branch path, as changes
of the entity that stands for it. -/
def topChgs : List RStmt → List Chg
  | [] => []
  | .add l q :: rest => .inner (.add l q) :: topChgs rest
  | .drop l k g d rs :: rest => .inner (.drop l k g d rs) :: topChgs rest
  | .atMove l k d ss t f :: rest => .inner (.atMove l k d ss t f) :: topChgs rest
  | .atSet l k f v :: rest => .inner (.byKey l k (.set f v)) :: topChgs rest
  | .atE l k c :: rest => .inner (.byKey l k c) :: topChgs rest
  | .forEach l b :: rest => .inner (.forEach l b) :: topChgs rest
  | _ :: rest => topChgs rest

theorem topChgs_cons (s : RStmt) (p : List RStmt) : topChgs (s :: p) = topChgs [s] ++ topChgs p := by
  cases s <;> simp [topChgs]

/-- What the front end guarantees about one member of a branch path. -/
def TopOk (r : RAggregate) : RStmt → Prop
  | .set f _ => r.Plain f
  | .append f _ => r.Plain f
  | .remove f _ => r.Plain f
  | .add l _ => l < r.lists.length
  | .drop l _ _ _ _ => l < r.lists.length
  | .atMove l _ _ _ _ _ => l < r.lists.length
  | .atSet l _ _ _ => l < r.lists.length
  | .atE l _ _ => l < r.lists.length
  | .forEach l _ => l < r.lists.length
  | .ite _ _ _ => False
  | _ => True

theorem eachEntity_eq (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value)
    (body : List EStmt) : ∀ items : List Value,
      eachEntity r ent a args body items = eachIn (fun v => execEs r ent a args v body v) items
  | [] => rfl
  | v :: rest => by simp only [eachEntity, eachIn, eachEntity_eq r ent a args body rest]

theorem plain_items (r : RAggregate) (X : Ent) (f : Nat) (hf : r.Plain f) (v : Value) (l : Nat)
    (hl : l < r.lists.length) :
    ({ X with fields := X.fields.set f v } : Ent).items (r.asEnt.list l).1 = X.items (r.asEnt.list l).1 := by
  have hne := hf l _ (List.getElem?_eq_getElem hl)
  have : (r.asEnt.list l).1 = (r.lists[l]).1 := by
    simp [REntity.list, RAggregate.asEnt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [this]
  simp [Ent.items, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

section
variable (r : RAggregate) (a : AggVal) (args : List Value)

/-- One member of a branch path, on the entity that stands for the
aggregate: its lists change alike. -/
theorem top_one (hr : r.Ok) (s : RStmt) (hs : TopOk r s) (cur mid : AggVal) (X : Ent)
    (hin : FieldsIn r cur) (hfo : FieldsOk r.asEnt X) (hrel : Rel r cur X)
    (h : execS r a args s cur = .ok mid) :
    ∃ Xm, execChgs r r.asEnt a args a.asEnt (topChgs [s]) X = .ok Xm ∧ Rel r mid Xm ∧
      FieldsIn r mid ∧ FieldsOk r.asEnt Xm := by
  have hb : ∀ l, l < r.lists.length → a.asEnt.items (r.asEnt.list l).1 = r.entities a l :=
    fun l hl => asEnt_items r a a.asEnt rfl l hl
  have hfin : ∀ l items, FieldsIn r (r.setList cur l items) := fun l items =>
    fieldsIn_setList r cur hin l items
  have hfo2 : ∀ f items, FieldsOk r.asEnt (X.setItems f items) := fun f items =>
    fieldsOk_setItems _ X hfo f items
  cases s with
  | move d ss t fill =>
    simp only [execS] at h
    split at h
    · cases h
      exact ⟨X, rfl, fun l hl => by rw [hrel l hl]; rfl, fun l x hx => hin l x hx, hfo⟩
    · cases h
  | set f v =>
    simp only [execS] at h; cases h
    exact ⟨X, rfl, fun l hl => by rw [hrel l hl, entities_setField r cur f _ hs],
      fun l x hx => by simpa using hin l x hx, hfo⟩
  | append f q =>
    simp only [execS] at h; cases h
    exact ⟨X, rfl, fun l hl => by rw [hrel l hl, entities_setField r cur f _ hs],
      fun l x hx => by simpa using hin l x hx, hfo⟩
  | remove f q =>
    simp only [execS] at h
    split at h
    · cases h
      exact ⟨X, rfl, fun l hl => by rw [hrel l hl, entities_setField r cur f _ hs],
        fun l x hx => by simpa using hin l x hx, hfo⟩
    · cases h; exact ⟨X, rfl, hrel, hin, hfo⟩
  | fail _ _ => simp [execS] at h
  | ite _ _ _ => exact absurd hs id
  | add l q =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next hnone =>
      cases h
      refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
      simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hnone]
  | drop l k g del rules =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · next hg =>
        cases h
        refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
        simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hfind, hg, if_true]
      · cases h
  | atMove l k d ss t fill =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · next hc =>
        cases h
        refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
        simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hfind, hc, if_true,
          hrel l hl]
      · cases h
  | atSet l k f v =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      cases h
      refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
      simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hfind, hrel l hl]
  | atE l k c =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next i hfind =>
      split at h
      · cases h
      · next e he =>
        cases h
        refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
        simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hfind, hrel l hl, he]
  | forEach l body =>
    have hl : l < r.lists.length := hs
    simp only [execS] at h
    split at h
    · cases h
    · next items hitems =>
      cases h
      refine ⟨_, ?_, rel_setList r hr cur X hin hfo hrel l hl _, hfin _ _, hfo2 _ _⟩
      rw [eachEntity_eq] at hitems
      simp only [topChgs, execChgs, execChg, execE, hb l hl, asEnt_entity, hitems]

theorem top_sim (hr : r.Ok) : ∀ (p : List RStmt) (cur cur' : AggVal) (X : Ent),
    (∀ s ∈ p, TopOk r s) → FieldsIn r cur → FieldsOk r.asEnt X → Rel r cur X →
    execSs r a args p cur = .ok cur' →
    ∃ X', execChgs r r.asEnt a args a.asEnt (topChgs p) X = .ok X' ∧ Rel r cur' X' ∧
      FieldsIn r cur'
  | [], cur, cur', X, _, hin, _, hrel, h => by
    simp only [execSs] at h; cases h; exact ⟨X, rfl, hrel, hin⟩
  | s :: p, cur, cur', X, hs, hin, hfo, hrel, h => by
    simp only [execSs] at h
    split at h
    · next mid hm =>
      obtain ⟨Xm, h1, hrel1, hin1, hfo1⟩ := top_one r a args hr s (hs s (by simp)) cur mid X hin hfo
        hrel hm
      obtain ⟨X', h2, hrel2, hin2⟩ := top_sim hr p mid cur' Xm (fun x hx => hs x (by simp [hx]))
        hin1 hfo1 hrel1 h
      exact ⟨X', by rw [topChgs_cons]; exact execChgs_append r _ a args _ _ _ _ _ _ h1 h2,
        hrel2, hin2⟩
    · cases h

end

/-! ## Branch paths -/

theorem execSs_append (r : RAggregate) (a : AggVal) (args : List Value) :
    ∀ (xs ys : List RStmt) (c c' c'' : AggVal), execSs r a args xs c = .ok c' →
      execSs r a args ys c' = .ok c'' → execSs r a args (xs ++ ys) c = .ok c''
  | [], ys, c, c', c'', h1, h2 => by simp only [execSs] at h1; cases h1; exact h2
  | x :: xs, ys, c, c', c'', h1, h2 => by
    simp only [execSs, List.cons_append] at h1 ⊢
    split at h1
    · next mid hm => (try rw [hm]); exact execSs_append r a args xs ys mid c' c'' h1 h2
    · cases h1

/-- A successful run of a body is a successful run of one of its branch
paths. -/
theorem path_exists (r : RAggregate) (a : AggVal) (args : List Value) :
    ∀ (body : List RStmt) (cur cur' : AggVal), execSs r a args body cur = .ok cur' →
      ∃ p ∈ pathsR body, execSs r a args p cur = .ok cur'
  | [], cur, cur', h => ⟨[], by simp [pathsR], h⟩
  | .ite c thn els :: rest, cur, cur', h => by
    simp only [execSs, execS] at h
    split at h
    · next mid hm =>
      obtain ⟨q, hq, hrun⟩ := path_exists r a args rest mid cur' h
      have hhead : ∃ h0 ∈ (if thn.isEmpty && els.isEmpty then [[]] else pathsR thn ++ pathsR els),
          execSs r a args h0 cur = .ok mid := by
        by_cases he : thn.isEmpty && els.isEmpty
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨[], by simp, ?_⟩
          split at hm <;> exact hm
        · rw [if_neg he]
          split at hm
          · obtain ⟨h0, hh0, hr0⟩ := path_exists r a args thn cur mid hm
            exact ⟨h0, List.mem_append_left _ hh0, hr0⟩
          · obtain ⟨h0, hh0, hr0⟩ := path_exists r a args els cur mid hm
            exact ⟨h0, List.mem_append_right _ hh0, hr0⟩
      obtain ⟨h0, hh0, hr0⟩ := hhead
      refine ⟨h0 ++ q, ?_, execSs_append r a args h0 q cur mid cur' hr0 hrun⟩
      simp only [pathsR, List.mem_flatMap, List.mem_map]
      exact ⟨h0, hh0, q, hq, rfl⟩
    · cases h
  | .move d ss t fill :: rest, cur, cur', h | .set d ss :: rest, cur, cur', h
  | .append d ss :: rest, cur, cur', h | .remove d ss :: rest, cur, cur', h
  | .add d ss :: rest, cur, cur', h | .drop d ss t fill g :: rest, cur, cur', h
  | .atMove d ss t fill g x :: rest, cur, cur', h | .atSet d ss t fill :: rest, cur, cur', h
  | .forEach d ss :: rest, cur, cur', h | .atE d ss t :: rest, cur, cur', h
  | .fail d ss :: rest, cur, cur', h => by
    simp only [execSs] at h
    split at h
    · next mid hm =>
      obtain ⟨q, hq, hrun⟩ := path_exists r a args rest mid cur' h
      refine ⟨_ :: q, by simp only [pathsR, List.mem_map]; exact ⟨q, hq, rfl⟩, ?_⟩
      simp only [execSs, hm]; exact hrun
    · cases h
  termination_by body => sizeOf body
  decreasing_by all_goals simp_wf; all_goals omega

/-- Branch paths have no `if`. -/
theorem pathsR_noIte : ∀ (body : List RStmt), ∀ p ∈ pathsR body, ∀ s ∈ p,
    ∀ c thn els, s ≠ .ite c thn els
  | [], p, hp, s, hs => by simp [pathsR] at hp; subst hp; simp at hs
  | .ite c thn els :: rest, p, hp, s, hs => by
    simp only [pathsR, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨h0, hh0, q, hq, rfl⟩ := hp
    rcases List.mem_append.1 hs with hs | hs
    · by_cases he : thn.isEmpty && els.isEmpty
      · rw [if_pos he] at hh0; simp at hh0; subst hh0; simp at hs
      · rw [if_neg he] at hh0
        rcases List.mem_append.1 hh0 with hh | hh
        · exact pathsR_noIte thn h0 hh s hs
        · exact pathsR_noIte els h0 hh s hs
    · exact pathsR_noIte rest q hq s hs
  | .move d ss t fill :: rest, p, hp, s, hs | .set d ss :: rest, p, hp, s, hs
  | .append d ss :: rest, p, hp, s, hs | .remove d ss :: rest, p, hp, s, hs
  | .add d ss :: rest, p, hp, s, hs | .drop d ss t fill g :: rest, p, hp, s, hs
  | .atMove d ss t fill g x :: rest, p, hp, s, hs | .atSet d ss t fill :: rest, p, hp, s, hs
  | .forEach d ss :: rest, p, hp, s, hs | .atE d ss t :: rest, p, hp, s, hs
  | .fail d ss :: rest, p, hp, s, hs => by
    simp only [pathsR, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases List.mem_cons.1 hs with rfl | hs
    · intro c thn els h; cases h
    · exact pathsR_noIte rest q hq s hs
  termination_by body => sizeOf body
  decreasing_by all_goals simp_wf; all_goals omega

/-! ## What `covers` gives for a branch path -/

theorem childChgs_topChgs (l k : Nat) : ∀ p : List RStmt,
    childChgs l k (topChgs p) = chgsTop l k p
  | [] => rfl
  | s :: p => by
    have ih := childChgs_topChgs l k p
    cases s <;> simp [topChgs, childChgs, chgsTop, ih]

theorem chainsTop_eq : ∀ p : List RStmt, chainsTop p = (topChgs p).flatMap chainsC
  | [] => rfl
  | s :: p => by
    have ih := chainsTop_eq p
    cases s <;> simp [topChgs, chainsTop, chainsC, chainsE, ih]

theorem ownBody_nil_of (cs : List Chg) (h : cs = []) : ownBody cs = [] := by subst h; rfl

/-- A chain whose changes are not empty is one the changes name. -/
theorem chain_mem : ∀ (D : List (Nat × Nat)) (cs : List Chg), chgsFrom cs D ≠ [] →
    D = [] ∨ D ∈ cs.flatMap chainsC
  | [], _, _ => .inl rfl
  | (l, k) :: D, cs, h => by
    right
    rcases chain_mem D (childChgs l k cs) h with rfl | hD
    · -- some change of `cs` names `(l, k)`
      have hne : childChgs l k cs ≠ [] := h
      clear h
      induction cs with
      | nil => exact absurd rfl hne
      | cons c cs ih =>
        rw [childChgs_cons] at hne
        by_cases hc : childChgs l k [c] = []
        · rw [hc, List.nil_append] at hne
          exact List.mem_flatMap.2 (by
            obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 (ih hne)
            exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩)
        · refine List.mem_flatMap.2 ⟨c, by simp, ?_⟩
          rcases c with _ | c
          · simp [childChgs] at hc
          · cases c <;> simp [childChgs] at hc <;> simp [chainsC, chainsE, hc]
    · obtain ⟨c', hc', hD'⟩ := List.mem_flatMap.1 hD
      clear h hD
      induction cs with
      | nil => simp [childChgs] at hc'
      | cons c cs ih =>
        rw [childChgs_cons] at hc'
        rcases List.mem_append.1 hc' with hc1 | hc1
        · refine List.mem_flatMap.2 ⟨c, by simp, ?_⟩
          rcases c with _ | c
          · simp [childChgs] at hc1
          · cases c <;> simp [childChgs] at hc1
            all_goals
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc1
              simp_all [chainsC, chainsE]
        · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 (ih hc1)
          exact List.mem_flatMap.2 ⟨x, List.mem_cons_of_mem _ hx, hm⟩

theorem loopsOf_mem (T : Name) (r : RAggregate) (l : Nat) (b : List EStmt) :
    ∀ p : List RStmt, RStmt.forEach l b ∈ p → ∀ x ∈ loopBodies T (r.entity l) b, x ∈ loopsOf T r p
  | [], h => by simp at h
  | s :: p, h => by
    intro x hx
    have ih := loopsOf_mem T r l b p
    rcases List.mem_cons.1 h with rfl | hp
    · simp only [loopsOf, List.mem_append]; exact .inl (by simpa [loopBodies] using hx)
    · cases s <;> simp only [loopsOf, List.mem_append] <;> first
        | exact ih hp x hx
        | exact Or.inr (ih hp x hx)

section
variable (program : List RAggregate) (lvl : LAggregate) (entT : REntity)
  (hcov : covers entT.name program lvl = true) (r : RAggregate) (hr : r ∈ program)
  (act : RAction) (hact : act ∈ r.actions) (hdel : act.delete = false)

include hcov hr hact hdel in
theorem cov_of_mem (p : List RStmt) (hp : p ∈ pathsR act.body) (b : List Stmt)
    (hb : b ∈ groupsOf entT.name r p ++ loopsOf entT.name r p) : Cov lvl b := by
  by_cases he : b = []
  · exact .inl he
  · right
    refine covers_mem entT.name program lvl hcov r hr act hact hdel b ?_
    simp only [levelBodies, List.mem_filter, List.mem_flatMap]
    exact ⟨⟨p, hp, hb⟩, by simpa [List.isEmpty_iff] using he⟩

include hcov hr hact hdel in
theorem group_cov (p : List RStmt) (hp : p ∈ pathsR act.body) (l k : Nat) (D : List (Nat × Nat))
    (hD : entAt (r.entity l) D = entT) : Cov lvl (ownBody (chgsFrom (chgsTop l k p) D)) := by
  by_cases he : ownBody (chgsFrom (chgsTop l k p) D) = []
  · exact .inl he
  · apply cov_of_mem program lvl entT hcov r hr act hact hdel p hp
    apply List.mem_append_left
    have hne : chgsFrom (topChgs p) ((l, k) :: D) ≠ [] := by
      intro h0
      simp only [chgsFrom, childChgs_topChgs] at h0
      exact he (by rw [h0]; rfl)
    rcases chain_mem _ _ hne with h0 | hmem
    · cases h0
    · rw [← chainsTop_eq] at hmem
      simp only [groupsOf, List.mem_filterMap]
      exact ⟨(l, k) :: D, hmem, by simp [hD]⟩

include hcov hr hact hdel in
theorem loop_cov (p : List RStmt) (hp : p ∈ pathsR act.body) (l : Nat) (b : List EStmt)
    (hb : RStmt.forEach l b ∈ p) : ∀ x ∈ loopBodies entT.name (r.entity l) b, Cov lvl x :=
  fun x hx => cov_of_mem program lvl entT hcov r hr act hact hdel p hp x
    (List.mem_append_right _ (loopsOf_mem _ r l b p hb x hx))

end

theorem topChgs_mem (c : Chg) : ∀ p : List RStmt, c ∈ topChgs p →
    (∀ l q, c = .inner (.add l q) → RStmt.add l q ∈ p) ∧
    (∀ l b, c = .inner (.forEach l b) → RStmt.forEach l b ∈ p) ∧
    ∃ s ∈ p, c ∈ topChgs [s]
  | [], h => by simp [topChgs] at h
  | s :: p, h => by
    rw [topChgs_cons] at h
    rcases List.mem_append.1 h with h | h
    · refine ⟨?_, ?_, s, by simp, h⟩
      · intro l q he; subst he; cases s <;> simp [topChgs] at h ⊢ <;> simp [h]
      · intro l b he; subst he; cases s <;> simp [topChgs] at h ⊢ <;> simp [h]
    · obtain ⟨h1, h2, s', hs', h3⟩ := topChgs_mem c p h
      exact ⟨fun l q he => List.mem_cons_of_mem _ (h1 l q he),
        fun l b he => List.mem_cons_of_mem _ (h2 l b he), s', List.mem_cons_of_mem _ hs', h3⟩

theorem topChgs_frame (r : RAggregate) (s : RStmt) (hs : TopOk r s) :
    ∀ c ∈ topChgs [s], Frame r.asEnt c := by
  intro c hc
  cases s <;> simp [topChgs] at hc <;> subst hc <;> exact ⟨_, rfl, hs⟩

/-! ## Whole actions and commands -/

/-- What the front end guarantees about one branch path of an action run
with `args`: its members are `TopOk`; each owned list is changed by one key
or as a whole (`E0222`, `E0234`); appended entities are new; loop bodies are
`LoopOk` at every depth; changes by identity are `Hyps` at every depth. -/
structure PathOk (lvl : LAggregate) (entT : REntity) (r : RAggregate) (args : List Value)
    (p : List RStmt) : Prop where
  stmts : ∀ s ∈ p, TopOk r s
  lin : ∀ l, l < r.lists.length → Lin (topChgs p) l
  fresh : ∀ l q, RStmt.add l q ∈ p → Deep (FreshP lvl entT) (r.entity l) (arg args q).toEnt
  loops : ∀ l b, RStmt.forEach l b ∈ p → LoopsDeep (r.entity l) b
  deep : ∀ l k, l < r.lists.length → DeepHyps lvl entT args (r.entity l) (chgsTop l k p)

/-- Every entity of every owned list of `a`, at every depth, is good. -/
def AggGood (lvl : LAggregate) (entT : REntity) (r : RAggregate) (a : AggVal) : Prop :=
  FieldsIn r a ∧
    ∀ l, l < r.lists.length → ∀ y ∈ r.entities a l, Deep (Good lvl entT) (r.entity l) y.toEnt

section
variable (program : List RAggregate) (lvl : LAggregate) (entT : REntity) (hl : LevelOk lvl entT)
  (hcov : covers entT.name program lvl = true) (r : RAggregate) (hr : r ∈ program)
  (hrok : r.Ok) (hall : ∀ l, l < r.lists.length → AllOk (r.entity l))

include hl hcov hr hrok hall in
/-- `step_good`: a successful action keeps every entity of the aggregate,
at every depth, good. -/
theorem step_good (act : RAction) (hact : act ∈ r.actions) (a a' : AggVal) (args : List Value)
    (hpaths : ∀ p ∈ pathsR act.body, PathOk lvl entT r args p) (ha : AggGood lvl entT r a)
    (h : exec r act a args = .ok (some a')) : AggGood lvl entT r a' := by
  have hdel := exec_change r act a a' args h
  obtain ⟨hbody, -⟩ := exec_body r act a a' args h
  obtain ⟨p, hp, hrun⟩ := path_exists r a args act.body a a' hbody
  have H := hpaths p hp
  have hX : Rel r a a.asEnt := fun l hl' => asEnt_items r a a.asEnt rfl l hl'
  have hfo : FieldsOk r.asEnt a.asEnt := asEnt_fieldsOk r a ha.1 a.asEnt rfl
  obtain ⟨X', hX', hrel', hin'⟩ := top_sim r a args hrok p a a' a.asEnt H.stmts ha.1 hfo hX hrun
  refine ⟨hin', fun l hl' y hy => ?_⟩
  rw [← hrel' l hl'] at hy
  have hk := kids_good lvl entT hl r a args r.asEnt (asEnt_ok r hrok) a.asEnt X' (topChgs p)
    (fun l hl' x hx => by rw [hX l hl'] at hx; exact ha.2 l hl' x hx) hfo
    (fun c hc => by
      obtain ⟨-, -, s, hs, hcs⟩ := topChgs_mem c p hc
      exact topChgs_frame r s (H.stmts s hs) c hcs)
    H.lin
    (fun l q hq => H.fresh l q ((topChgs_mem _ p hq).1 l q rfl))
    (fun l b hb => by
      have hfe := (topChgs_mem _ p hb).2.1 l b rfl
      have hlt : l < r.lists.length := H.stmts _ hfe
      exact ⟨H.loops l b hfe, hall l hlt,
        loop_cov program lvl entT hcov r hr act hact hdel p hp l b hfe⟩)
    (fun l hl' k x hx Y' hrunY => by
      rw [hX l hl'] at hx
      rw [childChgs_topChgs] at hrunY
      exact bykey_good lvl entT hl r a args (ha.2 l hl' x hx) (hall l hl') (chgsTop l k p) Y'
        (H.deep l k hl')
        (fun D hD => group_cov program lvl entT hcov r hr act hact hdel p hp l k D hD) hrunY)
    hX'
  exact hk l hl' y hy

/-- The aggregates a command can produce, as `Produced`, with what the front
end guarantees about entities (`PathOk`): made by a constructor whose
entities are new, or the result of a successful action. -/
inductive ProducedL : AggVal → Prop where
  | create (c : RCreate) (args : List Value) : c ∈ r.creates → FieldsIn r (create c args) →
      (∀ l, l < r.lists.length → ∀ y ∈ r.entities (create c args) l,
        Deep (FreshP lvl entT) (r.entity l) y.toEnt) →
      ProducedL (create c args)
  | step (act : RAction) (a a' : AggVal) (args : List Value) : ProducedL a → act ∈ r.actions →
      (∀ p ∈ pathsR act.body, PathOk lvl entT r args p) → exec r act a args = .ok (some a') →
      ProducedL a'

include hl hcov hr hrok hall in
theorem produced_good (a : AggVal) (hp : ProducedL lvl entT r a) : AggGood lvl entT r a := by
  induction hp with
  | create c args _ hin hfresh =>
    exact ⟨hin, fun l hl' y hy => fresh_good lvl entT hl.wf (hfresh l hl' y hy)⟩
  | step act a a' args _ hact hpaths h ih =>
    exact step_good program lvl entT hl hcov r hr hrok hall act hact a a' args hpaths ih h

include hl hcov hr hrok hall in
/-- `levels_safe`: when the model checker accepts the level of entity type
`entT` and the level `covers` what every action of the program can do to
one such entity, then in every aggregate a command produces, every entity
of type `entT`, at every depth, satisfies the level's invariants. Proved all
the way from the executor to the checker (`check_sound`). -/
theorem levels_safe (hacc : (check lvl.lower).violations = []) (a : AggVal)
    (hp : ProducedL lvl entT r a) :
    ∀ l, l < r.lists.length → ∀ y ∈ r.entities a l,
      Deep (fun ent v => ent = entT → ∀ inv ∈ lvl.invariants, inv.2.evalT (lv ent v) none = true)
        (r.entity l) y.toEnt := by
  intro l hl' y hy
  exact Deep.mono (fun ent v hg he => reach_safe lvl hl.wf hacc _ (hg.2 he))
    ((produced_good program lvl entT hl hcov r hr hrok hall a hp).2 l hl' y hy)

end

end Entia.Run
