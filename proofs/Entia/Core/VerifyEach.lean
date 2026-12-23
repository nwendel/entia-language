import Entia.Core.Stacks

/-!
# What a step makes of an entity (SPEC.md §7.45.9)

The step of an action says what a `for each`, at any depth, and a change by
identity, at any depth, make of an entity as an expression
(`Entia.Verify.eachItem`, `byIdentity`). This file proves that where the
run (`Entia.Run.execE`) makes an entity, the expression comes to the same
one (`eachItem_sim`, `byIdentity_sim`), up to what its states hold, which
no invariant reads (`SameE`).
-/

namespace Entia.Verify
open Entia.Core Entia.Run

/-! ## What is in scope -/

theorem prefix_get {α : Type} (P U : List α) (i : Nat) (v : α) (h : P[i]? = some v) :
    (P ++ U)[i]? = some v := by
  have hi : i < P.length := by
    cases Nat.lt_or_ge i P.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at h
  rw [List.getElem?_append_left hi]; exact h

theorem findIdx_lt {α : Type} (p : α → Bool) : ∀ (xs : List α) (i : Nat),
    findIdx p xs = some i → i < xs.length
  | [], i, h => by simp [findIdx] at h
  | x :: xs, i, h => by
    simp only [findIdx] at h
    split at h
    · cases h; simp
    · cases hi : findIdx p xs with
      | none => simp [hi] at h
      | some j =>
        simp [hi] at h
        have := findIdx_lt p xs j hi
        simp; omega

theorem eq_true_atom (v : Value) :
    Value.eq v (.bool true) = (match v with | .bool b => b | _ => false) := by
  cases v <;> simp [Value.eq]

/-- What an expression of the step reads outside any loop: `B` starts with
the aggregate before the step, the action's arguments and, from
`c.tags`, the states of the aggregate; the let slots below `next` hold
what the action worked out. `args` are the arguments and what was worked
out, as the run reads them. -/
structure Reads (c : Ctx) (r : RAggregate) (a : AggVal) (args : List Value) (next : Nat)
    (B L : List Value) : Prop where
  lists : c.lists = r.lists.map (·.1)
  before : B[0]? = some (.record r.name a.fields)
  flen : a.fields.length = c.fields.length
  arg : ∀ p, p < c.n → B[1 + p]? = some (Run.arg args p)
  slot : ∀ j, j < next → L[j]? = some (Run.arg args (c.n + j))
  tagv : ∀ i, i < c.dims → B[c.tags + i]? = some (.int (stateOf a.dims i))

theorem scope_get (S B : List Value) (d i : Nat) (h : S.length = d) : (S ++ B)[d + i]? = B[i]? := by
  subst h
  rw [List.getElem?_append_right (by omega)]
  congr 1; omega

section
variable {call : Nat → List Value → Except Failure Value} {c : Ctx} {r : RAggregate} {a : AggVal}
  {args : List Value} {next : Nat} {B L : List Value}

/-- The expression comes to the entity `x`, up to what states hold. -/
def Made (call : Nat → List Value → Except Failure Value) (E L : List Value) (item : Expr)
    (x : Ent) : Prop :=
  ∃ y : Ent, eval call E L item = .ok y.toValue ∧ SameE y x

theorem Made.withField {E : List Value} {item e : Expr} {x : Ent} (h : Made call E L item x)
    (f : Nat) {v w : Value} (he : eval call E L e = .ok v) (hv : Same v w) :
    Made call E L (.entityWith item [(f, e)]) { x with fields := x.fields.set f w } := by
  obtain ⟨y, hy, hs⟩ := h
  refine ⟨{ y with fields := y.fields.set f v }, ?_, hs.set f hv⟩
  simp [eval, hy, he, evalFields, replaceFields, bind, Except.bind, pure, Except.pure,
    Ent.toValue, Value.toEnt]

theorem Made.moved {E : List Value} {item : Expr} {x : Ent} (h : Made call E L item x)
    (d t : Nat) (held : List Value) :
    Made call E L (.entityMove item d t []) { x with dims := x.dims.set d (t, held) } := by
  obtain ⟨y, hy, hs⟩ := h
  refine ⟨{ y with dims := y.dims.set d (t, []) }, ?_, hs.move d t _ _⟩
  simp [eval, evalAll, hy, bind, Except.bind, pure, Except.pure, Ent.toValue, Value.toEnt]

theorem Made.chosen {E : List Value} {cond thn els : Expr} {x : Ent} {b : Bool}
    (hc : eval call E L cond = .ok (.bool b))
    (h : Made call E L (if b then thn else els) x) : Made call E L (.choose cond thn els) x := by
  obtain ⟨y, hy, hs⟩ := h
  refine ⟨y, ?_, hs⟩
  cases b <;> simpa [eval, hc, bind, Except.bind] using hy

theorem eval_fieldOf {E : List Value} {e : Expr} {y : Ent} (h : eval call E L e = .ok y.toValue)
    (f : Nat) : eval call E L (.field e f) = .ok (y.fields.getD f .none) := by
  simp only [eval, h, ok_bind, Ent.toValue]; rfl

theorem eval_update {E : List Value} {e pos item : Expr} {lv w : Value} {i : Nat}
    (h : eval call E L e = .ok lv) (hp : eval call E L pos = .ok (.int (i : Int)))
    (hi : eval call ((lv.items.getD i .none).toEnt.toValue :: E) L item = .ok w) :
    eval call E L (.listUpdate e pos item) = .ok (.list (lv.items.set i w)) := by
  simp only [eval, h, hp, ok_bind, Int.toNat_natCast, hi]; rfl

theorem eval_choose {E : List Value} {cond thn els : Expr} {b : Bool}
    (hc : eval call E L cond = .ok (.bool b)) :
    eval call E L (.choose cond thn els) = eval call E L (if b then thn else els) := by
  simp only [eval, hc, ok_bind]; cases b <;> rfl

theorem byFound_eval {E : List Value} {pos : Expr} {i : Nat}
    (h : eval call E L pos = .ok (.int (i : Int))) :
    eval call E L (byFound pos) = .ok (.bool true) := by
  simp [byFound, eval, h, OrderOp.holds, bind, Except.bind, pure, Except.pure]

/-- What `removed` leaves of the list. -/
theorem removed_eval {E : List Value} {list item otherwise : Expr} {lv x o : Value}
    (hl : eval call E L list = .ok lv) (hx : eval call E L item = .ok x)
    (ho : eval call E L otherwise = .ok o) :
    eval call E L (removed list item otherwise) =
      .ok (match findIdx (fun v => v.eq x) lv.items with
        | some i => .list (lv.items.eraseIdx i)
        | none => o) := by
  have hp : eval call E L (.listFind list none item) =
      .ok (.int (match findIdx (fun v => v.eq x) lv.items with
        | some i => (i : Int)
        | none => -1)) := by
    simp only [eval, hl, hx, ok_bind, Value.part]; rfl
  unfold removed
  generalize Expr.listFind list none item = pos at hp ⊢
  cases hi : findIdx (fun v => v.eq x) lv.items with
  | none =>
    simp only [hi] at hp
    rw [eval_choose (b := false) (by
      simp [byFound, eval, hp, OrderOp.holds, bind, Except.bind, pure, Except.pure])]
    exact ho
  | some i =>
    simp only [hi] at hp
    rw [eval_choose (byFound_eval hp)]
    simp only [_root_.if_true, eval, hl, hp, ok_bind, Int.toNat_natCast]
    rfl

/-- A value given to a field (`Ctx.setVal`), inside the `S` maps around;
`old` is the field before the step. -/
theorem setVal_eval (hr : Reads c r a args next B L) {S : List Value} {before : Expr} {f : Nat}
    {old : Value} (hb : eval call (S ++ B) L (.field before f) = .ok old) (v : Val)
    (hfit : valFits c next v = true) :
    eval call (S ++ B) L (c.setVal S.length before f v) = .ok (Val.eval args old v) := by
  have harg : ∀ p, p < c.n → eval call (S ++ B) L (.param (S.length + 1 + p)) =
      .ok (Run.arg args p) := by
    intro p hp
    simp only [eval, show S.length + 1 + p = S.length + (1 + p) by omega, scope_get S B _ _ rfl,
      hr.arg p hp]
  cases v with
  | param p =>
    simp only [valFits, Bool.or_eq_true, decide_eq_true_eq] at hfit
    by_cases hpn : p < c.n
    · simpa [hpn, Ctx.setVal, Val.eval] using harg p hpn
    · have := hr.slot (p - c.n) (by omega)
      rw [show c.n + (p - c.n) = p by omega] at this
      simp [hpn, Ctx.setVal, eval, Val.eval, this]
  | some p =>
    simp only [valFits, decide_eq_true_eq] at hfit
    have := harg p hfit
    simp only [Ctx.setVal, eval] at this ⊢
    simp only [this, ok_bind]; rfl
  | appended p =>
    simp only [valFits, decide_eq_true_eq] at hfit
    have := harg p hfit
    simp only [Ctx.setVal, eval] at this hb ⊢
    simp only [hb, this, ok_bind]; rfl
  | removed p =>
    simp only [valFits, decide_eq_true_eq] at hfit
    simp only [Ctx.setVal]
    rw [removed_eval hb (harg p hfit) hb]
    simp only [Val.eval]
    cases findIdx (fun v => v.eq (Run.arg args p)) old.items <;> rfl

/-! ## Reading an expression inside more maps -/

/-- The expressions a change by identity finds its entities with. -/
inductive Finds : Expr → Prop
  | param (p : Nat) : Finds (.param p)
  | field {e : Expr} (f : Nat) : Finds e → Finds (.field e f)
  | itemAt {e p : Expr} : Finds e → Finds p → Finds (.itemAt e p)
  | listFind {e k : Expr} (f : Option Nat) : Finds e → Finds k → Finds (.listFind e f k)

theorem Finds.lift {e : Expr} (h : Finds e) (N E L : List Value) :
    eval call (N ++ E) L (Expr.lift 0 N.length e) = eval call E L e := by
  induction h with
  | param p =>
    simp only [Expr.lift, Nat.zero_le, _root_.if_true, eval]
    rw [Nat.add_comm, scope_get N E _ _ rfl]
  | field f _ ih => simp only [Expr.lift, eval, ih]
  | itemAt _ _ ih1 ih2 => simp only [Expr.lift, eval, ih1, ih2]
  | listFind f _ _ ih1 ih2 => simp only [Expr.lift, eval, ih1, ih2]

theorem finds_pos (ent : REntity) {list : Expr} (h : Finds list) (k base : Nat) :
    Finds (byPos ent list k base) := .listFind _ h (.param _)

theorem finds_one (ent : REntity) {list : Expr} (h : Finds list) (k base : Nat) :
    Finds (.itemAt list (byPos ent list k base)) := .itemAt h (finds_pos ent h k base)

/-! ## Changes by identity -/

theorem byPos_eval (hr : Reads c r a args next B L) {S : List Value} {list : Expr} {vs : List Value}
    {lv : Value} (hl : eval call (S ++ B) L list = .ok lv) (hvs : lv.items = vs)
    (ent : REntity) (k i : Nat) (hk : k < c.n) (hf : findKey ent vs (Run.arg args k) = some i) :
    eval call (S ++ B) L (byPos ent list k S.length) = .ok (.int (i : Int)) := by
  have hkey : (S ++ B)[S.length + 1 + k]? = some (Run.arg args k) := by
    rw [show S.length + 1 + k = S.length + (1 + k) by omega, scope_get S B _ _ rfl]
    exact hr.arg k hk
  unfold findKey at hf
  simp only [byPos, eval, hl, hkey, hvs, ok_bind, pure, Except.pure, Value.part, hf]

/-- The entity found is the one the run finds. -/
theorem byOne_eval {E : List Value} {list pos : Expr} {lv : Value} {i : Nat}
    (hl : eval call E L list = .ok lv) (hp : eval call E L pos = .ok (.int (i : Int)))
    (hi : i < lv.items.length) :
    eval call E L (.itemAt list pos) = .ok (lv.items.getD i .none) := by
  cases lv with
  | list vs =>
    simp only [Value.items] at hi ⊢
    simp [eval, hl, hp, List.getD_eq_getElem?_getD, hi, bind, Except.bind, pure, Except.pure]
  | _ => simp [Value.items] at hi

/-- What the run does with entity `x`, `b` before the step, at the end of
a change by identity: a move is a requirement there (`EStmt.atMove`). -/
def LeafRun (r : RAggregate) (ent : REntity) (a : AggVal) (args : List Value) (b : Ent) :
    EStmt → Ent → Ent → Prop
  | .move d ss t fill, x, x' => ss.contains (stateOf b.dims d) = true ∧
      x' = { x with dims := setDim x.dims ent.dims b.dims args noPick d t fill }
  | s, x, x' => execE r ent a args b s x = .ok x'

/-- What a change by identity gives (`byIdentity`), for the run of it that
makes `x'` of `x`: found, a move's sources pass, the position is `i`, and
the entity made. -/
def Gives (call : Nat → List Value → Except Failure Value) (E L : List Value) (depth : Nat)
    (found : Expr) (src : Option Expr) (item : Expr) (x x' : Ent) : Prop :=
  eval call E L found = .ok (.bool true) ∧
  (∀ t, src = some t → eval call E L t = .ok (.bool true)) ∧
  ∀ (N : List Value) (y : Ent), N.length + 1 = depth → SameE y x →
    Made call (y.toValue :: N ++ E) L item x'

theorem byLeaf_sim (hr : Reads c r a args next B L) {S : List Value} (ent : REntity)
    {one found : Expr} (hfin : Finds one) {b : Ent}
    (hone : eval call (S ++ B) L one = .ok b.toValue)
    (hfound : eval call (S ++ B) L found = .ok (.bool true)) (depth : Nat) :
    ∀ (e : EStmt) (fd : Expr) (src : Option Expr) (item : Expr) (x x' : Ent),
      oneFits c next e = true →
      byLeaf c ent one found S.length depth e = some (fd, src, item) →
      LeafRun r ent a args b e x x' → Gives call (S ++ B) L depth fd src item x x' := by
  have hlift : ∀ (N : List Value) (y : Value) e, Finds e → N.length + 1 = depth →
      eval call (y :: N ++ (S ++ B)) L (Expr.lift 0 depth e) = eval call (S ++ B) L e := by
    intro N y e he hN
    subst hN
    exact he.lift (y :: N) (S ++ B) L
  have harg : ∀ (N : List Value) (y : Value) p, N.length + 1 = depth → p < c.n →
      (y :: N ++ (S ++ B))[S.length + depth + 1 + p]? = some (Run.arg args p) := by
    intro N y p hN hp
    rw [← List.append_assoc]
    rw [show S.length + depth + 1 + p = (y :: N ++ S).length + (1 + p) by simp; omega,
      scope_get _ B _ _ rfl]
    exact hr.arg p hp
  have hself : ∀ (N : List Value) (y x : Ent), SameE y x →
      Made call (y.toValue :: N ++ (S ++ B)) L (.param 0) x :=
    fun N y x h => ⟨y, by simp [eval], h⟩
  intro e fd src item x x' hfit hby hrun
  cases e with
  | set f v =>
    simp only [byLeaf, Option.some.injEq, Prod.mk.injEq] at hby
    obtain ⟨rfl, rfl, rfl⟩ := hby
    simp only [LeafRun, execE, Except.ok.injEq] at hrun
    subst hrun
    refine ⟨hfound, by simp, fun N y hN hy => ?_⟩
    have hb' : eval call ((y.toValue :: N ++ S) ++ B) L (Expr.lift 0 depth one) = .ok b.toValue := by
      rw [List.append_assoc, hlift N _ one hfin hN, hone]
    have hv := setVal_eval (call := call) hr (S := y.toValue :: N ++ S) (eval_fieldOf hb' f) v
      (by simpa [oneFits] using hfit)
    rw [show (y.toValue :: N ++ S).length = S.length + depth by simp; omega, List.append_assoc] at hv
    exact (hself N y x hy).withField f hv rfl
  | move d ss t fill =>
    simp only [byLeaf, Option.some.injEq, Prod.mk.injEq] at hby
    obtain ⟨rfl, rfl, rfl⟩ := hby
    obtain ⟨hsrc, rfl⟩ := hrun
    refine ⟨hfound, ?_, fun N y hN hy => ?_⟩
    · intro t' ht
      cases ht
      have hst : eval call (S ++ B) L (.entityState one d) = .ok (.int (stateOf b.dims d)) := by
        simp [eval, hone, bind, Except.bind, pure, Except.pure, Ent.toValue, Value.toEnt]
      rw [isAny_eval call _ L _ _ hst ss, hsrc]
    · exact (hself N y x hy).moved d t _
  | add l p =>
    simp only [byLeaf] at hby
    split at hby
    · simp only [Option.some.injEq, Prod.mk.injEq] at hby
      obtain ⟨rfl, rfl, rfl⟩ := hby
      simp only [LeafRun, execE] at hrun
      split at hrun
      · cases hrun
      · simp only [Except.ok.injEq] at hrun
        subst hrun
        simp only [oneFits, decide_eq_true_eq] at hfit
        refine ⟨hfound, by simp, fun N y hN hy => ?_⟩
        refine (hself N y x hy).withField _ (v := .list (b.items (ent.list l).1 ++ [Run.arg args p]))
          ?_ rfl
        simp only [eval, hlift N _ one hfin hN, hone, harg N _ p hN hfit]
        simp [bind, Except.bind, pure, Except.pure, Ent.toValue, Ent.items]
    · cases hby
  | drop l k g del rules =>
    simp only [byLeaf] at hby
    split at hby
    · simp only [Option.some.injEq, Prod.mk.injEq] at hby
      obtain ⟨rfl, rfl, rfl⟩ := hby
      simp only [LeafRun, execE] at hrun
      split at hrun
      · cases hrun
      · rename_i i hi
        split at hrun
        · simp only [Except.ok.injEq] at hrun
          subst hrun
          simp only [oneFits, decide_eq_true_eq] at hfit
          have hlist : eval call (S ++ B) L (.field one (ent.list l).1) =
              .ok (b.fields.getD (ent.list l).1 .none) := by
            simp [eval, hone, bind, Except.bind, pure, Except.pure, Ent.toValue]
          have hp := byPos_eval (call := call) hr hlist rfl (ent.list l).2 k i hfit hi
          refine ⟨?_, by simp, fun N y hN hy => ?_⟩
          · simp only [eval, hfound, byFound_eval hp, bind, Except.bind]; rfl
          · refine (hself N y x hy).withField _ (v := .list ((b.items (ent.list l).1).eraseIdx i))
              ?_ rfl
            have hpl := hlift N y.toValue _ (finds_pos (ent.list l).2 (hfin.field (ent.list l).1) k
              S.length) hN
            simp only [eval, hlift N _ one hfin hN, hone, hpl, hp]
            simp [bind, Except.bind, pure, Except.pure, Ent.toValue, Ent.items]
        · cases hrun
    · cases hby
  | setEach f l p => simp [byLeaf] at hby
  | ite cond thn els => simp [byLeaf] at hby
  | fail name payload => simp [byLeaf] at hby
  | atMove l k d ss t fill => simp [byLeaf] at hby
  | byKey l k e => simp [byLeaf] at hby
  | forEach l body => simp [byLeaf] at hby

/-- One level of a change by identity: the entity found is changed in the
list as it is so far, where it was before the step. -/
theorem nestBy_sim {E : List Value} {pos : Expr} {i j depth f : Nat} {found iFound iPos item it : Expr}
    {src src' : Option Expr} {p : Expr} {x x1 : Ent}
    (hpos : eval call E L pos = .ok (.int (i : Int))) (hf : Finds iPos)
    (hj : eval call E L iPos = .ok (.int (j : Int)))
    (hin : Gives call E L (depth + 1) iFound src item ((x.items f).getD j .none).toEnt x1)
    (h : nestBy pos depth f (some (iFound, src, iPos, item)) = some (found, src', p, it)) :
    p = pos ∧ Gives call E L depth found src' it x
      (x.setItems f ((x.items f).set j x1.toValue)) := by
  simp only [nestBy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := hin
  refine ⟨rfl, ?_, h2, fun N y hN hy => ?_⟩
  · simp only [eval, byFound_eval hpos, h1, bind, Except.bind]; rfl
  · obtain ⟨z, hz, hzx⟩ := h3 (y.toValue :: N) ((y.items f).getD j .none).toEnt (by simp; omega)
      (same_getD (hy.items f) j).ent
    have hself : eval call (y.toValue :: N ++ E) L (.param 0) = .ok y.toValue := by simp [eval]
    refine Made.withField ⟨y, hself, hy⟩ f (v := .list ((y.items f).set j z.toValue)) ?_
      (same_list.mpr (same_set (hy.items f) j hzx.value))
    subst hN
    exact eval_update (eval_fieldOf hself f)
      ((hf.lift (call := call) (y.toValue :: N) E L).trans hj) hz

theorem leaf_of_exec {ent : REntity} {b x x' : Ent} {e : EStmt} (hm : e.isMove = false)
    (h : execE r ent a args b e x = .ok x') : LeafRun r ent a args b e x x' := by
  cases e <;> first | exact h | simp [EStmt.isMove] at hm

/-- The end of a change by identity (`byLeaf`), of the entity of the list
the run finds. -/
theorem leaf (hr : Reads c r a args next B L) {S : List Value} {e : EStmt} {ent : REntity}
    {list : Expr} {lv : Value} {k i depth : Nat} {fd : Expr} {src : Option Expr} {pos item : Expr}
    {x x' : Ent} (hfin : Finds list) (hl : eval call (S ++ B) L list = .ok lv)
    (hwf : ∀ v, v ∈ lv.items → ∀ q w, w ∈ ent.under v q → w.toEnt.toValue = w)
    (hk : k < c.n) (hfit : oneFits c next e = true)
    (hfind : findKey ent lv.items (Run.arg args k) = some i)
    (hrun : LeafRun r ent a args (lv.items.getD i .none).toEnt e x x')
    (heq : byIdentity c ent list k S.length depth e =
      (byLeaf c ent (.itemAt list (byPos ent list k S.length)) (byFound (byPos ent list k S.length))
        S.length depth e).map fun (fd, src, item) => (fd, src, byPos ent list k S.length, item))
    (hby : byIdentity c ent list k S.length depth e = some (fd, src, pos, item)) :
    Finds pos ∧ eval call (S ++ B) L pos = .ok (.int (i : Int)) ∧
      Gives call (S ++ B) L depth fd src item x x' := by
  rw [heq] at hby
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hby
  obtain ⟨fd', src', item', hleaf, rfl, rfl, rfl, rfl⟩ := hby
  have hp := byPos_eval (call := call) hr hl rfl ent k i hk hfind
  have hi := findIdx_lt _ _ _ hfind
  have hone := byOne_eval hl hp hi
  have hmem : lv.items.getD i .none ∈ lv.items := by simp [List.getD_eq_getElem?_getD, hi]
  have hbv := hwf _ hmem [] (lv.items.getD i .none) (by simp [REntity.under])
  rw [← hbv] at hone
  exact ⟨finds_pos ent hfin k S.length, hp, byLeaf_sim hr ent (finds_one ent hfin k S.length) hone
    (byFound_eval hp) depth e _ _ _ x x' hfit hleaf hrun⟩

/-- **A change by identity at any depth** (§7.45.9): where the run changes
the entity of `vs` it finds, the step finds it at the same position, and
the entity it makes is the run's. -/
theorem byIdentity_sim (hr : Reads c r a args next B L) {S : List Value} :
    ∀ (e : EStmt) (ent : REntity) (list : Expr) (lv : Value) (k i depth : Nat) (fd : Expr)
      (src : Option Expr) (pos item : Expr) (x x' : Ent),
      Finds list → eval call (S ++ B) L list = .ok lv →
      (∀ v, v ∈ lv.items → ∀ q w, w ∈ ent.under v q → w.toEnt.toValue = w) →
      k < c.n → oneFits c next e = true →
      findKey ent lv.items (Run.arg args k) = some i →
      LeafRun r ent a args (lv.items.getD i .none).toEnt e x x' →
      byIdentity c ent list k S.length depth e = some (fd, src, pos, item) →
      Finds pos ∧ eval call (S ++ B) L pos = .ok (.int (i : Int)) ∧
        Gives call (S ++ B) L depth fd src item x x'
  | .byKey l k' e, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf, hk, hfit,
      hfind, hrun, hby => by
    simp only [byIdentity] at hby
    split at hby
    · rename_i hll
      simp only [oneFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfit
      obtain ⟨⟨hk', hm⟩, hfit⟩ := hfit
      have hp := byPos_eval (call := call) hr hl rfl ent k i hk hfind
      have hi := findIdx_lt _ _ _ hfind
      have hone := byOne_eval hl hp hi
      have hmem : lv.items.getD i .none ∈ lv.items := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hbv := hwf _ hmem [] (lv.items.getD i .none) (by simp [REntity.under])
      rw [← hbv] at hone
      generalize hb : (lv.items.getD i .none).toEnt = b at hone hrun hbv
      simp only [LeafRun, execE] at hrun
      split at hrun
      · cases hrun
      · rename_i j hj
        split at hrun
        · cases hrun
        · rename_i x1 hx1
          simp only [Except.ok.injEq] at hrun
          subst hrun
          cases hin : byIdentity c (ent.list l).2
              (.field (.itemAt list (byPos ent list k S.length)) (ent.list l).1) k' S.length
              (depth + 1) e with
          | none => simp [hin, nestBy] at hby
          | some res =>
            obtain ⟨iF, src1, iPos, it1⟩ := res
            rw [hin] at hby
            obtain ⟨hf1, hp1, hg1⟩ := byIdentity_sim hr e (ent.list l).2 _ _ k' j (depth + 1) iF src1
              iPos it1 ((x.items (ent.list l).1).getD j .none).toEnt x1
              ((finds_one ent hfin k S.length).field _) (eval_fieldOf hone _)
              (fun v hv q w hw => hwf _ hmem (l :: q) w (by
                simp only [REntity.under, List.mem_flatMap]
                exact ⟨v, by rw [hb]; simpa [REntity.itemsOf, hll] using hv, hw⟩))
              hk' hfit hj (leaf_of_exec hm hx1) hin
            obtain ⟨rfl, hg⟩ := nestBy_sim hp hf1 hp1 hg1 hby
            exact ⟨finds_pos ent hfin k S.length, hp, hg⟩
    · cases hby
  | .atMove l k' d ss t fill, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf,
      hk, hfit, hfind, hrun, hby => by
    simp only [byIdentity] at hby
    split at hby
    · rename_i hll
      simp only [oneFits, decide_eq_true_eq] at hfit
      have hp := byPos_eval (call := call) hr hl rfl ent k i hk hfind
      have hi := findIdx_lt _ _ _ hfind
      have hone := byOne_eval hl hp hi
      have hmem : lv.items.getD i .none ∈ lv.items := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hbv := hwf _ hmem [] (lv.items.getD i .none) (by simp [REntity.under])
      rw [← hbv] at hone
      generalize hb : (lv.items.getD i .none).toEnt = b at hone hrun hbv
      simp only [LeafRun, execE] at hrun
      split at hrun
      · cases hrun
      · rename_i j hj
        split at hrun
        · rename_i hsrc
          simp only [Except.ok.injEq] at hrun
          subst hrun
          have hfin' := (finds_one ent hfin k S.length).field (ent.list l).1
          have hl' := eval_fieldOf hone (ent.list l).1
          have hp' := byPos_eval (call := call) hr hl' rfl (ent.list l).2 k' j hfit hj
          have hj' := findIdx_lt _ _ _ hj
          have hone' := byOne_eval hl' hp' hj'
          have hmem' : (b.fields.getD (ent.list l).1 .none).items.getD j .none ∈
              (b.fields.getD (ent.list l).1 .none).items := by
            have : j < (b.fields.getD (ent.list l).1 .none).items.length := hj'
            generalize (b.fields.getD (ent.list l).1 .none).items = vs at this ⊢
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
            exact List.getElem_mem _
          have hbv' := hwf _ hmem [l] ((b.fields.getD (ent.list l).1 .none).items.getD j .none) (by
            simp only [REntity.under, List.mem_flatMap, List.mem_singleton]
            exact ⟨_, by rw [hb]; simpa [REntity.itemsOf, hll] using hmem', rfl⟩)
          rw [← hbv'] at hone'
          cases hin : byLeaf c (ent.list l).2 (.itemAt (.field (.itemAt list
              (byPos ent list k S.length)) (ent.list l).1) (byPos (ent.list l).2 (.field (.itemAt list
              (byPos ent list k S.length)) (ent.list l).1) k' S.length))
              (byFound (byPos (ent.list l).2 (.field (.itemAt list
              (byPos ent list k S.length)) (ent.list l).1) k' S.length)) S.length (depth + 1)
              (.move d ss t fill) with
          | none => simp [byLeaf] at hin
          | some res =>
            obtain ⟨iF, src1, it1⟩ := res
            rw [hin] at hby
            have hg1 := byLeaf_sim hr (ent.list l).2 (finds_one _ hfin' k' S.length) hone'
              (byFound_eval hp') (depth + 1) (.move d ss t fill) iF src1 it1
              ((x.items (ent.list l).1).getD j .none).toEnt _ rfl hin ⟨hsrc, rfl⟩
            obtain ⟨rfl, hg⟩ := nestBy_sim hp (finds_pos _ hfin' k' S.length) hp' hg1 hby
            exact ⟨finds_pos ent hfin k S.length, hp, hg⟩
        · cases hrun
    · cases hby
  | .move d ss t fill, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf, hk,
      hfit, hfind, hrun, hby => leaf hr hfin hl hwf hk hfit hfind hrun rfl hby
  | .set f v, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf, hk,
      hfit, hfind, hrun, hby => leaf hr hfin hl hwf hk hfit hfind hrun rfl hby
  | .add l p, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf, hk,
      hfit, hfind, hrun, hby => leaf hr hfin hl hwf hk hfit hfind hrun rfl hby
  | .drop l k' g del rules, ent, list, lv, k, i, depth, fd, src, pos, item, x, x', hfin, hl, hwf, hk,
      hfit, hfind, hrun, hby => leaf hr hfin hl hwf hk hfit hfind hrun rfl hby
  | .setEach _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hby
  | .ite _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hby
  | .fail _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hby
  | .forEach _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hby => by
    simp [byIdentity, byLeaf] at hby

/-- A change by identity inside a `for each` (`eachBy`), of an entity in
one of the lists of the loop's entity `b`. -/
theorem eachBy_sim (hr : Reads c r a args next B L) {s : List Value} {b : Ent} {n : Nat}
    (hself : eval call (s ++ B) L (.param 0) = .ok b.toValue) (hlen : s.length = n + 1)
    {item item' : Expr} {x x1 : Ent} (hitem : Made call (s ++ B) L item x) {ent : REntity} {f : Nat}
    (hunder : ∀ v, v ∈ (b.fields.getD f .none).items → ∀ q w, w ∈ ent.under v q →
      w.toEnt.toValue = w)
    {k i : Nat} {e : EStmt} (hk : k < c.n) (hfit : oneFits c next e = true)
    (hfind : findKey ent (b.items f) (Run.arg args k) = some i)
    (hrun : LeafRun r ent a args ((b.items f).getD i .none).toEnt e ((x.items f).getD i .none).toEnt x1)
    (h : eachBy item f (byIdentity c ent (.field (.param 0) f) k (n + 1) 1 e) = some item') :
    Made call (s ++ B) L item' (x.setItems f ((x.items f).set i x1.toValue)) := by
  simp only [eachBy, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨found, src, pos, changed, hby, rfl⟩ := h
  rw [← hlen] at hby
  obtain ⟨_, hp, h1, h2, h3⟩ := byIdentity_sim hr e ent _ _ k i 1 found src pos changed _ x1
    ((Finds.param 0).field f) (eval_fieldOf hself f) hunder hk hfit hfind hrun hby
  have hcond : eval call (s ++ B) L (match (generalizing := false) src with
      | some t => .and found t
      | none => found) = .ok (.bool true) := by
    cases src with
    | none => exact h1
    | some t => simp only [eval, h1, h2 t rfl, ok_bind]; rfl
  refine Made.chosen hcond ?_
  obtain ⟨y, hy, hyx⟩ := hitem
  obtain ⟨z, hz, hzx⟩ := h3 [] ((y.items f).getD i .none).toEnt rfl (same_getD (hyx.items f) i).ent
  exact Made.withField ⟨y, hy, hyx⟩ f (v := .list ((y.items f).set i z.toValue))
    (eval_update (eval_fieldOf hy f) hp hz) (same_list.mpr (same_set (hyx.items f) i hzx.value))

/-! ## Conditions inside a `for each` -/

/-- Every condition on data in a condition is one `want` says yes to. -/
def dataWant (want : Nat → Nat → Bool) : LExpr → Bool
  | .data l p => want l p
  | .not e => dataWant want e
  | .and a b => dataWant want a && dataWant want b
  | .or a b => dataWant want a && dataWant want b
  | _ => true

theorem dataWant_of (n next : Nat) (ok : Nat → Bool) : ∀ e : LExpr,
    dataFits n next e = true → dataAt ok e = true →
    dataWant (fun l p => ok l && (n ≤ p && p - n < next)) e = true
  | .data _ _, h1, h2 => by
    simp only [dataFits, dataAt, dataWant] at *
    simp [h1, h2]
  | .not e, h1, h2 => dataWant_of n next ok e h1 h2
  | .and x y, h1, h2 | .or x y, h1, h2 => by
    simp only [dataFits, dataAt, dataWant, Bool.and_eq_true] at *
    exact ⟨dataWant_of n next ok x h1.1 h2.1, dataWant_of n next ok y h1.2 h2.2⟩
  | .is _ _, _, _ | .lit _, _, _ | .all _ _ _, _, _ | .any _ _ _, _, _ | .each _ _, _, _
  | .line _ _, _, _ | .sub _ _ _ _, _, _ | .value _, _, _ => rfl

theorem memberTest_eval (call : Nat → List Value → Except Failure Value) (params lets : List Value)
    (r : RAggregate) (a : AggVal) (dims : Nat) (line : List DimVal) (tag lineE : Nat → Expr)
    (data : Nat → Nat → Option Expr) (o : LExpr → Bool)
    (htag : ∀ d, d < dims → eval call params lets (tag d) = .ok (.int (stateOf a.dims d)))
    (hline : ∀ d, eval call params lets (lineE d) = .ok (.int (stateOf line d)))
    (want : Nat → Nat → Bool)
    (hdata : ∀ l p e, want l p = true → data l p = some e →
      ∃ v, eval call params lets e = .ok v ∧ o (.data l p) = Value.eq v (.bool true))
    (quant : LExpr → Option Expr)
    (hquant : ∀ q x, quant q = some x →
      eval call params lets x = .ok (.bool (evalOn r a (some line) (q.fill o)))) :
    ∀ (t : LExpr) (e : Expr), memberDims dims t = true → dataWant want t = true →
      memberTest tag lineE data quant t = some e →
      eval call params lets e = .ok (.bool (evalOn r a (some line) (t.fill o)))
  | .is d ss, e, hd, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp only [memberDims, decide_eq_true_eq] at hd
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (tag d) _ (htag d hd) ss
  | .line d ss, e, _, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simpa [evalOn, LExpr.fill] using isAny_eval call params lets (lineE d) _ (hline d) ss
  | .lit b, e, _, _, h => by
    simp only [memberTest, Option.some.injEq] at h
    subst h
    simp [eval, evalOn, LExpr.fill]
  | .data l p, e, _, hw, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨v, hv, ho⟩ := hdata l p x (by simpa [dataWant] using hw) hx
    simp [eval, hv, evalOn, LExpr.fill, ho, bind, Except.bind, pure, Except.pure]
  | .value _, _, hd, _, _ => by simp [memberDims] at hd
  | .not t, e, hd, hw, h => by
    simp only [memberTest, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [memberDims] at hd
    simp [eval, memberTest_eval call params lets r a dims line tag lineE data o htag hline want hdata quant hquant
      t x hd (by simpa [dataWant] using hw) hx, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
  | .and t u, e, hd, hw, h => by
    simp only [memberDims, Bool.and_eq_true] at hd
    simp only [dataWant, Bool.and_eq_true] at hw
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := memberTest_eval call params lets r a dims line tag lineE data o htag hline want hdata quant hquant
        t x hd.1 hw.1 hx
      have h2 := memberTest_eval call params lets r a dims line tag lineE data o htag hline want hdata quant hquant
        u y hd.2 hw.2 hy
      cases h3 : evalOn r a (some line) (t.fill o) <;>
        cases h4 : evalOn r a (some line) (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .or t u, e, hd, hw, h => by
    simp only [memberDims, Bool.and_eq_true] at hd
    simp only [dataWant, Bool.and_eq_true] at hw
    simp only [memberTest] at h
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      subst h
      have h1 := memberTest_eval call params lets r a dims line tag lineE data o htag hline want hdata quant hquant
        t x hd.1 hw.1 hx
      have h2 := memberTest_eval call params lets r a dims line tag lineE data o htag hline want hdata quant hquant
        u y hd.2 hw.2 hy
      cases h3 : evalOn r a (some line) (t.fill o) <;>
        cases h4 : evalOn r a (some line) (u.fill o) <;>
        simp [eval, h1, h2, h3, h4, evalOn, LExpr.fill, bind, Except.bind, pure, Except.pure]
    · cases h
  | .all l d ss, e, _, _, h => hquant _ _ (by simpa [memberTest] using h)
  | .any l d ss, e, _, _, h => hquant _ _ (by simpa [memberTest] using h)
  | .each l p, e, _, _, h => hquant _ _ (by simpa [memberTest] using h)
  | .sub al l d ss, e, _, _, h => hquant _ _ (by simpa [memberTest] using h)

theorem allTrue_eq (g : Value → Bool) : ∀ vs : List Value,
    allTrue (vs.map fun v => .bool (g v)) = .ok (.bool (vs.all g))
  | [] => rfl
  | v :: rest => by simp [allTrue, allTrue_eq g rest]

theorem mapM_pure_ok (f : Value → Except Failure Value) (g : Value → Value) :
    ∀ vs : List Value, (∀ v, v ∈ vs → f v = .ok (g v)) → vs.mapM f = .ok (vs.map g)
  | [], _ => rfl
  | v :: rest, h => by
    simp [List.mapM_cons, h v (by simp), mapM_pure_ok f g rest
      (fun w hw => h w (List.mem_cons_of_mem _ hw)), bind, Except.bind, pure, Except.pure]

theorem eval_listAll {E : List Value} {e item : Expr} {lv : Value} (h : eval call E L e = .ok lv)
    (g : Value → Bool) (hg : ∀ v, eval call (v :: E) L item = .ok (.bool (g v))) :
    eval call E L (.listAll e item) = .ok (.bool (lv.items.all g)) := by
  simp only [eval, h, ok_bind]
  rw [mapM_pure_ok _ (fun v => .bool (g v)) _ (fun v _ => hg v), ok_bind, allTrue_eq]

theorem eval_not {E : List Value} {e : Expr} {b : Bool} (h : eval call E L e = .ok (.bool b)) :
    eval call E L (.not e) = .ok (.bool (!b)) := by
  simp [eval, h, bind, Except.bind, pure, Except.pure]

theorem state_eval (E : List Value) (v : Value) (d : Nat) (ss : List Nat) :
    eval call (v :: E) L (isAny (.entityState (.param 0) d) ss) =
      .ok (.bool (ss.contains (stateOf v.toEnt.dims d))) :=
  isAny_eval call _ L _ _ (by simp [eval, bind, Except.bind, pure, Except.pure]) ss

theorem not_all_not (g : Value → Bool) (vs : List Value) :
    (!vs.all fun v => !g v) = vs.any g := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [← ih, Bool.not_and]

/-- A test over an owned list of the aggregate (`Ctx.quantAt`), where
parameter `depth` is the aggregate before the step, comes to the test. -/
theorem quantAt_top (E : List Value) (depth : Nat) (hlists : c.lists = r.lists.map (·.1))
    (hflen : a.fields.length = c.fields.length)
    (hbefore : E[depth]? = some (.record r.name a.fields)) (ent : REntity)
    (line : Option (List DimVal)) :
    ∀ (q : LExpr) (x : Expr), (∀ al l d ss, q ≠ .sub al l d ss) →
      c.quantAt ent depth q = some x → eval call E L x = .ok (.bool (evalOn r a line q)) := by
  have hagg : ∀ l, l < c.lists.length → c.lists.getD l 0 < c.fields.length →
      ∃ lv, eval call E L (.field (.param depth) (c.lists.getD l 0)) = .ok lv ∧
        lv.items = r.entities a l := by
    intro l hl hf
    have hf' : c.lists.getD l 0 < a.fields.length := by rw [hflen]; exact hf
    refine ⟨a.fields.getD (c.lists.getD l 0) .none, ?_, ?_⟩
    · simp only [eval, hbefore, ok_bind]
      simp [List.getD_eq_getElem?_getD] at hf' ⊢
      simp [hf', pure, Except.pure]
    · have hl' : l < r.lists.length := by
        have := congrArg List.length hlists; simp at this; omega
      rw [hlists]
      simp [RAggregate.entities, List.getD_eq_getElem?_getD, hl']
  intro q x hsub h
  cases q with
  | all l d ss =>
    simp only [Ctx.quantAt] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      obtain ⟨lv, hlv, hitems⟩ := hagg l hc.1 hc.2
      rw [eval_listAll hlv _ (fun v => state_eval E v d ss), hitems]
      rfl
    · cases h
  | any l d ss =>
    simp only [Ctx.quantAt] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      obtain ⟨lv, hlv, hitems⟩ := hagg l hc.1 hc.2
      rw [eval_not (eval_listAll hlv _ (fun v => eval_not (state_eval E v d ss))), hitems,
        not_all_not]
      rfl
    · cases h
  | each l p =>
    simp only [Ctx.quantAt] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases h
      obtain ⟨lv, hlv, hitems⟩ := hagg l hc.1 hc.2
      rw [eval_listAll hlv _ (fun v => tagTest_eval call (v :: E) L v.toEnt.dims _
        (fun d => by simp [eval, bind, Except.bind, pure, Except.pure]) p), hitems]
      rfl
    · cases h
  | sub al l d ss => exact absurd rfl (hsub al l d ss)
  | _ => simp [Ctx.quantAt] at h

/-- A test over an owned list inside the `S` maps around (`Ctx.quantAt`). -/
theorem quantAt_eval (hr : Reads c r a args next B L) {S : List Value} {b : Ent} (ent : REntity)
    (hb : eval call (S ++ B) L (.param 0) = .ok b.toValue) (line : List DimVal) :
    ∀ (q : LExpr) (x : Expr), c.quantAt ent S.length q = some x →
      eval call (S ++ B) L x = .ok (.bool (evalOn r a (some line) (q.fill (atomOf r a args ent b)))) := by
  intro q x h
  have h0 : (S ++ B)[S.length]? = some (.record r.name a.fields) := by
    have := scope_get S B S.length 0 rfl
    rw [Nat.add_zero] at this
    rw [this]; exact hr.before
  have htop := quantAt_top (call := call) (L := L) (S ++ B) S.length hr.lists hr.flen h0 ent (some line) q x
  cases q with
  | all l d ss => exact htop (by simp) h
  | any l d ss => exact htop (by simp) h
  | each l p => exact htop (by simp) h
  | sub al l d ss =>
    cases al with
    | true =>
      simp only [Ctx.quantAt] at h
      split at h
      · rename_i hl
        cases h
        rw [eval_listAll (eval_fieldOf hb _) _ (fun v => state_eval (S ++ B) v d ss)]
        simp [LExpr.fill, evalOn, atomOf, subOf, REntity.itemsOf, hl, Ent.items]
      · cases h
    | false =>
      simp only [Ctx.quantAt] at h
      split at h
      · rename_i hl
        cases h
        rw [eval_not (eval_listAll (eval_fieldOf hb _) _
          (fun v => eval_not (state_eval (S ++ B) v d ss))), not_all_not]
        simp [LExpr.fill, evalOn, atomOf, subOf, REntity.itemsOf, hl, Ent.items]
      · cases h
  | _ => simp [Ctx.quantAt] at h

/-! ## The body of a `for each` -/

/-- The values worked out for the loops below owned list `o`
(§7.12.13), at every path: what the step reads on a stack is the value the
run finds for its entity. -/
def ValsOk (call : Nat → List Value → Except Failure Value) (c : Ctx) (r : RAggregate) (a : AggVal)
    (args : List Value) (next : Nat) (B L : List Value) (o : Nat) (vals : List (Nat × Expr)) : Prop :=
  ∀ q s, s ∈ stacksOf r a o q → ∀ k e l, k < next →
    eachAt vals k (pathFields (r.entity o) q) = some e → (loopPaths r.lists)[l]? = some (o :: q) →
    eval call (s ++ B) L e = .ok (r.loopValue a l (Run.arg args (c.n + k)) (s.headD .none))

/-- The list a nested `for each` makes, given what its body makes of each
entity. -/
theorem eachIn_map {E : List Value} {item : Expr} (run : Ent → Except Failure Ent) :
    ∀ (vs out : List Value),
      (∀ v, v ∈ vs → ∀ x, run v.toEnt = .ok x → Made call (v :: E) L item x) →
      eachIn run vs = .ok out →
      ∃ ys, vs.mapM (fun v => eval call (v :: E) L item) = .ok ys ∧ ys.map bare = out.map bare
  | [], out, _, h => by
    simp only [eachIn, Except.ok.injEq] at h; subst h; exact ⟨[], rfl, rfl⟩
  | v :: rest, out, hv, h => by
    simp only [eachIn] at h
    split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · rename_i done hdone
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨y, hy, hyx⟩ := hv v (by simp) x hx
        obtain ⟨ys, hys, hsame⟩ := eachIn_map run rest done
          (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hdone
        refine ⟨y.toValue :: ys, ?_, ?_⟩
        · simp [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]
        · have := hyx.value
          unfold Same at this
          simp [hsame, this]

mutual
/-- **A member of a `for each`, at any depth** (§7.45.9): the entity the
step makes of it is the run's. `s` is the stack the loop is at. -/
theorem oneItem_sim (hr : Reads c r a args next B L) (hents : AllEnts r a) (o : Nat)
    (vals : List (Nat × Expr)) (hvals : ValsOk call c r a args next B L o vals) :
    ∀ (e : EStmt) (q : List Nat) (s : List Value) (item item' : Expr) (x x' : Ent),
      s ∈ stacksOf r a o q → oneFits c next e = true →
      loopFits r.lists o (entUnder (r.entity o) q) q e = true →
      oneItem c vals (entUnder (r.entity o) q) (pathFields (r.entity o) q) e item = some item' →
      execE r (entUnder (r.entity o) q) a args (s.headD .none).toEnt e x = .ok x' →
      Made call (s ++ B) L item x → Made call (s ++ B) L item' x'
  | e, q, s, item, item', x, x', hs, hfit, hloop, hone, hexec, hitem => by
    have hlen : s.length = (pathFields (r.entity o) q).length + 1 := by
      rw [stacksOf_length hs, pathFields_length]
    have hself : eval call (s ++ B) L (.param 0) = .ok (s.headD .none).toEnt.toValue := by
      rw [hents.head hs]
      cases s with
      | nil => simp at hlen
      | cons v s => simp [eval]
    have harg : ∀ p, p < c.n → (s ++ B)[s.length + 1 + p]? = some (Run.arg args p) := by
      intro p hp
      rw [show s.length + 1 + p = s.length + (1 + p) by omega, scope_get s B _ _ rfl]
      exact hr.arg p hp
    have hunder : ∀ l, l < (entUnder (r.entity o) q).lists.length → ∀ v,
        v ∈ ((s.headD .none).toEnt.fields.getD ((entUnder (r.entity o) q).list l).1 .none).items →
        ∀ q' w, w ∈ ((entUnder (r.entity o) q).list l).2.under v q' → w.toEnt.toValue = w := by
      intro l hl v hv q' w hw
      have hv' : (v :: s) ∈ stacksOf r a o (q ++ [l]) :=
        stacksOf_push hs (by simpa [REntity.itemsOf, hl, Ent.items] using hv)
      exact hents.below hv' q' w (by rw [entUnder_append]; exact hw)
    generalize hent : entUnder (r.entity o) q = ent at *
    cases e with
    | set f v =>
      simp only [oneItem, Option.some.injEq] at hone
      subst hone
      simp only [execE, Except.ok.injEq] at hexec
      subst hexec
      exact hitem.withField f (by
        rw [← hlen]; exact setVal_eval hr (eval_fieldOf hself f) v (by simpa [oneFits] using hfit)) rfl
    | setEach f l p =>
      simp only [oneItem] at hone
      split at hone
      · rename_i hp
        simp only [Option.map_eq_some_iff] at hone
        obtain ⟨e2, he2, rfl⟩ := hone
        simp only [execE, Except.ok.injEq] at hexec
        subst hexec
        simp only [oneFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
        have hv := hvals q s hs (p - c.n) e2 l hfit.2 he2 (by simpa [loopFits] using hloop)
        rw [show c.n + (p - c.n) = p by omega] at hv
        exact hitem.withField f hv (by rw [hents.head hs]; rfl)
      · cases hone
    | move d ss t fill =>
      simp only [oneItem, Option.some.injEq] at hone
      subst hone
      have hst : eval call (s ++ B) L (.entityState (.param 0) d) =
          .ok (.int (stateOf (s.headD .none).toEnt.dims d)) := by
        have := hself
        simp only [eval] at this ⊢
        simp [this, bind, Except.bind, pure, Except.pure, Ent.toValue, Value.toEnt]
      refine Made.chosen (isAny_eval call _ L _ _ hst ss) ?_
      simp only [execE] at hexec
      split at hexec
      · rename_i hsrc
        simp only [Except.ok.injEq] at hexec
        subst hexec
        rw [hsrc]
        exact hitem.moved d t _
      · rename_i hsrc
        simp only [Except.ok.injEq] at hexec
        subst hexec
        simp only [Bool.not_eq_true] at hsrc
        rw [hsrc]
        exact hitem
    | add l p =>
      simp only [oneItem] at hone
      split at hone
      · simp only [Option.some.injEq] at hone
        subst hone
        simp only [execE] at hexec
        split at hexec
        · cases hexec
        · simp only [Except.ok.injEq] at hexec
          subst hexec
          simp only [oneFits, decide_eq_true_eq] at hfit
          refine hitem.withField _ (v := .list _) ?_ rfl
          have := harg p hfit
          rw [hlen, show (pathFields (r.entity o) q).length + 1 + 1 + p =
            (pathFields (r.entity o) q).length + 2 + p by omega] at this
          have hf := eval_fieldOf hself (ent.list l).1
          simp only [eval] at hf ⊢
          simp only [hf, this, ok_bind]
          rfl
      · cases hone
    | drop l k g del rules =>
      simp only [oneItem] at hone
      split at hone
      · simp only [Option.some.injEq] at hone
        subst hone
        simp only [execE] at hexec
        split at hexec
        · cases hexec
        · rename_i i hi
          split at hexec
          · simp only [Except.ok.injEq] at hexec
            subst hexec
            simp only [oneFits, decide_eq_true_eq] at hfit
            have hf := eval_fieldOf hself (ent.list l).1
            have hp := byPos_eval (call := call) hr hf rfl (ent.list l).2 k i hfit hi
            rw [hlen] at hp
            refine Made.chosen (byFound_eval hp) ?_
            refine hitem.withField _ (v := .list _) ?_ rfl
            simp only [eval] at hf ⊢
            simp only [hf, hp, ok_bind, Int.toNat_natCast]
            rfl
          · cases hexec
      · cases hone
    | atMove l k d ss t fill =>
      simp only [oneItem] at hone
      split at hone
      · rename_i hll
        simp only [execE] at hexec
        split at hexec
        · cases hexec
        · rename_i i hi
          split at hexec
          · rename_i hsrc
            simp only [Except.ok.injEq] at hexec
            subst hexec
            simp only [oneFits, decide_eq_true_eq] at hfit
            exact eachBy_sim hr hself hlen hitem (hunder l hll) hfit rfl hi
              (e := .move d ss t fill) (by simp only [LeafRun]; simpa using hsrc) hone
          · cases hexec
      · cases hone
    | byKey l k e =>
      simp only [oneItem] at hone
      split at hone
      · rename_i hll
        simp only [execE] at hexec
        split at hexec
        · cases hexec
        · rename_i i hi
          split at hexec
          · cases hexec
          · rename_i x1 hx1
            simp only [Except.ok.injEq] at hexec
            subst hexec
            simp only [oneFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfit
            exact eachBy_sim hr hself hlen hitem (hunder l hll) hfit.1.1 hfit.2 hi
              (leaf_of_exec hfit.1.2 hx1) hone
      · cases hone
    | forEach l body =>
      simp only [oneItem] at hone
      split at hone
      · rename_i hll
        simp only [Option.map_eq_some_iff] at hone
        obtain ⟨e2, he2, rfl⟩ := hone
        simp only [execE] at hexec
        split at hexec
        · cases hexec
        · rename_i out hout
          simp only [Except.ok.injEq] at hexec
          subst hexec
          have hent' : entUnder (r.entity o) (q ++ [l]) = (ent.list l).2 := by
            rw [entUnder_append, hent]
          have hpath : pathFields (r.entity o) (q ++ [l]) =
              pathFields (r.entity o) q ++ [(ent.list l).1] := by
            rw [pathFields_append, hent]
          obtain ⟨ys, hys, hsame⟩ := eachIn_map (call := call) (L := L) (E := s ++ B) (item := e2) _ _ out
            (fun v hv x1 hx1 => by
              have hs' : (v :: s) ∈ stacksOf r a o (q ++ [l]) :=
                stacksOf_push hs (by rw [hent]; simpa [REntity.itemsOf, hll] using hv)
              have hv' := hents.head hs'
              exact eachItem_sim hr hents o vals hvals body (q ++ [l]) (v :: s) (.param 0) e2 v.toEnt
                x1 hs' (by simpa [oneFits] using hfit)
                (by rw [hent']; simpa [loopFits] using hloop) (by rw [hent', hpath]; exact he2)
                (by rw [hent']; exact hx1)
                ⟨v.toEnt, by simp only [List.headD_cons] at hv'; simp [eval, hv'], rfl⟩)
            hout
          refine hitem.withField _ (v := .list ys) ?_ (same_list.mpr hsame)
          have hf := eval_fieldOf hself (ent.list l).1
          simp only [eval] at hf ⊢
          simp only [hf, ok_bind]
          simp only [Ent.items] at hys
          simp only [hys, ok_bind]
          rfl
      · cases hone
    | ite cond thn els =>
      simp only [oneFits, Bool.and_eq_true] at hfit
      obtain ⟨⟨⟨hdims, hdf⟩, hthn⟩, hels⟩ := hfit
      simp only [loopFits, Bool.and_eq_true] at hloop
      obtain ⟨⟨hda, hlt⟩, hle⟩ := hloop
      simp only [oneItem] at hone
      split at hone
      · rename_i ec ea eb hec hea heb
        simp only [Option.some.injEq] at hone
        subst hone
        have hcond := memberTest_eval call (s ++ B) L r a c.dims (s.headD .none).toEnt.dims
          (fun d => .param ((pathFields (r.entity o) q).length + 1 + c.tags + d))
          (fun d => .entityState (.param 0) d) _ (atomOf r a args ent (s.headD .none).toEnt)
          (fun d hd => by
            have := scope_get s B s.length (c.tags + d) rfl
            rw [hr.tagv d hd] at this
            simp only [eval, ← hlen, Nat.add_assoc]
            simp only [this])
          (fun d => by
            have := hself
            simp only [eval] at this ⊢
            simp [this, bind, Except.bind, pure, Except.pure, Ent.toValue, Value.toEnt])
          (fun l p => ((loopPaths r.lists)[l]? == some (o :: q)) && (c.n ≤ p && p - c.n < next))
          (by
            intro l p e2 hw he2
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
            obtain ⟨hl, hp, hpn⟩ := hw
            simp only [hp, _root_.if_true] at he2
            have hv := hvals q s hs (p - c.n) e2 l hpn he2 hl
            rw [show c.n + (p - c.n) = p by omega] at hv
            refine ⟨_, hv, ?_⟩
            rw [eq_true_atom, ← hents.head hs]
            rfl)
          (c.quantAt ent ((pathFields (r.entity o) q).length + 1))
          (by rw [← hlen]; exact quantAt_eval hr ent hself _)
          cond ec hdims (dataWant_of c.n next _ cond hdf hda) hec
        refine Made.chosen hcond ?_
        simp only [execE] at hexec
        split at hexec
        · rename_i hc
          rw [hc]
          exact eachItem_sim hr hents o vals hvals thn q s item ea x x' hs hthn (by rw [hent]; exact hlt)
            (by rw [hent]; exact hea) (by rw [hent]; exact hexec) hitem
        · rename_i hc
          simp only [Bool.not_eq_true] at hc
          rw [hc]
          exact eachItem_sim hr hents o vals hvals els q s item eb x x' hs hels (by rw [hent]; exact hle)
            (by rw [hent]; exact heb) (by rw [hent]; exact hexec) hitem
      · cases hone
    | fail name payload => simp [oneItem] at hone

/-- **The body of a `for each`, at any depth**, likewise. -/
theorem eachItem_sim (hr : Reads c r a args next B L) (hents : AllEnts r a) (o : Nat)
    (vals : List (Nat × Expr)) (hvals : ValsOk call c r a args next B L o vals) :
    ∀ (body : List EStmt) (q : List Nat) (s : List Value) (item item' : Expr) (x x' : Ent),
      s ∈ stacksOf r a o q → eachFits c next body = true →
      loopsFit r.lists o (entUnder (r.entity o) q) q body = true →
      eachItem c vals (entUnder (r.entity o) q) (pathFields (r.entity o) q) body item = some item' →
      execEs r (entUnder (r.entity o) q) a args (s.headD .none).toEnt body x = .ok x' →
      Made call (s ++ B) L item x → Made call (s ++ B) L item' x'
  | [], q, s, item, item', x, x', _, _, _, hone, hexec, hitem => by
    simp only [eachItem, Option.some.injEq] at hone
    simp only [execEs, Except.ok.injEq] at hexec
    subst hone hexec
    exact hitem
  | e :: rest, q, s, item, item', x, x', hs, hfit, hloop, hone, hexec, hitem => by
    simp only [eachFits, Bool.and_eq_true] at hfit
    simp only [loopsFit, Bool.and_eq_true] at hloop
    simp only [eachItem] at hone
    split at hone
    · rename_i i1 h1
      simp only [execEs] at hexec
      split at hexec
      · rename_i mid hmid
        exact eachItem_sim hr hents o vals hvals rest q s i1 item' mid x' hs hfit.2 hloop.2 hone hexec
          (oneItem_sim hr hents o vals hvals e q s item i1 x mid hs hfit.1 hloop.1 h1 hmid hitem)
      · cases hexec
    · cases hone
end

end
end Entia.Verify
