import Entia.Core.Expr

/-!
# Keeping what is made changes no value (SPEC.md §12.4)

Evaluation is written once and runs in two ways (`Makes`): `Except Failure`
gives a value and nothing else, which is what the theorems about functions
are about, and `Keeping` keeps the aggregates the constructors gave too,
which is how a run works. `callFn_keeping`: both give the same, with the
numbers of the made aggregates taken off (`Value.plain`). So a theorem about
the value of a function holds of what a run computes.

`made_new`: what is kept is what the constructor gave, under its own number.
-/

namespace Entia.Run
open Entia.Core

mutual
/-- The value without who holds the aggregates in it. -/
def Value.plain : Value → Value
  | .some v => .some v.plain
  | .list vs => .list (Value.plainAll vs)
  | .record n vs => .record n (Value.plainAll vs)
  | .case n i v => .case n i v.plain
  | .entity n fs ds _ => .entity n (Value.plainAll fs) (Value.plainDims ds)
  | .bool b => .bool b
  | .int n => .int n
  | .text s => .text s
  | .dec s => .dec s
  | .none => .none

def Value.plainAll : List Value → List Value
  | [] => []
  | v :: vs => v.plain :: Value.plainAll vs

def Value.plainDims : List (Nat × List Value) → List (Nat × List Value)
  | [] => []
  | (s, vs) :: ds => (s, Value.plainAll vs) :: Value.plainDims ds
end

theorem plainAll_map : ∀ vs : List Value, Value.plainAll vs = vs.map Value.plain
  | [] => rfl
  | v :: vs => by simp [Value.plainAll, plainAll_map vs]

/-- A state with its fields, without the numbers in them. -/
def plainDim (d : DimVal) : DimVal := (d.1, d.2.map Value.plain)

theorem plainDims_map : ∀ ds : List DimVal, Value.plainDims ds = ds.map plainDim
  | [] => rfl
  | (s, vs) :: ds => by simp [Value.plainDims, plainDims_map ds, plainAll_map, plainDim]

@[simp] theorem plain_some (v : Value) : (Value.some v).plain = .some v.plain := rfl
@[simp] theorem plain_list (vs : List Value) : (Value.list vs).plain = .list (vs.map Value.plain) := by
  simp [Value.plain, plainAll_map]
@[simp] theorem plain_record (n : Name) (vs : List Value) :
    (Value.record n vs).plain = .record n (vs.map Value.plain) := by
  simp [Value.plain, plainAll_map]
@[simp] theorem plain_case (n : Name) (i : Nat) (v : Value) :
    (Value.case n i v).plain = .case n i v.plain := rfl
@[simp] theorem plain_entity (n : Name) (fs : List Value) (ds : List DimVal) (k : Holder) :
    (Value.entity n fs ds k).plain = .entity n (fs.map Value.plain) (ds.map plainDim) := by
  simp [Value.plain, plainAll_map, plainDims_map]
@[simp] theorem plain_bool (b : Bool) : (Value.bool b).plain = .bool b := rfl
@[simp] theorem plain_int (n : Int) : (Value.int n).plain = .int n := rfl
@[simp] theorem plain_text (s : String) : (Value.text s).plain = .text s := rfl
@[simp] theorem plain_dec (s : String) : (Value.dec s).plain = .dec s := rfl
@[simp] theorem plain_none : Value.none.plain = .none := rfl

/-! ## What evaluation reads of a value has no numbers in it -/

mutual
theorem eqBy_plain : ∀ (d : Bool) (a b : Value), a.plain.eqBy d b.plain = a.eqBy d b
  | _, .some a, b => by
    cases b <;> simp only [Value.plain, Value.eqBy]
    exact eqBy_plain _ a _
  | _, .list as, b => by
    cases b <;> simp only [Value.plain, Value.eqBy]
    exact eqAll_plain _ as _
  | _, .record _ as, b => by
    cases b <;> simp only [Value.plain, Value.eqBy]
    exact eqAll_plain _ as _
  | _, .case _ _ a, b => by
    cases b <;> simp only [Value.plain, Value.eqBy]
    rw [eqBy_plain _ a]
  | _, .bool _, b | _, .int _, b | _, .text _, b | _, .dec _, b | _, .none, b | _, .entity .., b => by
    cases b <;> simp only [Value.plain, Value.eqBy]

theorem eqAll_plain : ∀ (d : Bool) (as bs : List Value),
    Value.eqAll d (Value.plainAll as) (Value.plainAll bs) = Value.eqAll d as bs
  | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => rfl
  | d, a :: as, b :: bs => by
    simp only [Value.plainAll, Value.eqAll]
    rw [eqBy_plain d a, eqAll_plain d as]
end

theorem eq_plain (a b : Value) : a.plain.eq b.plain = a.eq b := eqBy_plain false a b

theorem items_plain (v : Value) : v.plain.items = v.items.map Value.plain := by
  cases v <;> simp [Value.items]

/-- An entity without the numbers in it. -/
def Ent.plain (e : Ent) : Ent :=
  { name := e.name, fields := e.fields.map Value.plain, dims := e.dims.map plainDim }

theorem toEnt_plain (v : Value) : v.plain.toEnt = v.toEnt.plain := by
  cases v <;> simp [Value.toEnt, Ent.plain]

theorem toValue_plain (e : Ent) : e.toValue.plain = e.plain.toValue := by
  simp [Ent.toValue, Ent.plain]

theorem getD_plain (vs : List Value) (i : Nat) :
    (vs.map Value.plain).getD i .none = (vs.getD i .none).plain := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases vs[i]? <;> rfl

theorem dim_plain (ds : List DimVal) (d : Nat) :
    (ds.map plainDim).getD d (0, []) = plainDim (ds.getD d (0, [])) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ds[d]? <;> rfl

theorem part_plain (v : Value) (f : Option Nat) : v.plain.part f = (v.part f).plain := by
  cases f with
  | none => rfl
  | some f => simp only [Value.part, toEnt_plain, Ent.plain, getD_plain]

theorem partText_plain (v : Value) : partText v.plain = partText v := by
  cases v <;> simp [partText]

theorem joinTexts_plain : ∀ vs : List Value, joinTexts (vs.map Value.plain) = joinTexts vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, joinTexts, partText_plain, joinTexts_plain vs]

theorem pickFields_plain (vs : List Value) : ∀ is : List Nat,
    pickFields (vs.map Value.plain) is = (pickFields vs is).map (·.map Value.plain)
  | [] => rfl
  | i :: is => by
    simp only [pickFields, pickFields_plain vs is, List.getElem?_map]
    cases vs[i]? <;> cases pickFields vs is <;> rfl

/-- A field with the value it is set to, without the numbers in it. -/
def plainField (c : Nat × Value) : Nat × Value := (c.1, c.2.plain)

theorem replaceFields_plain : ∀ (cs : List (Nat × Value)) (vs : List Value),
    replaceFields (vs.map Value.plain) (cs.map plainField) = (replaceFields vs cs).map Value.plain
  | [], _ => rfl
  | (i, v) :: cs, vs => by
    simp only [List.map_cons, plainField, replaceFields, ← List.map_set]
    exact replaceFields_plain cs _

theorem allTrue_plain : ∀ vs : List Value,
    allTrue (vs.map Value.plain) = (allTrue vs).map Value.plain
  | [] => rfl
  | v :: vs => by
    cases v <;> simp only [List.map_cons, plain_bool, plain_int, plain_text, plain_dec, plain_none,
      plain_some, plain_list, plain_record, plain_case, plain_entity, allTrue, allTrue_plain vs] <;>
      try rfl
    cases allTrue vs with
    | error => rfl
    | ok w => cases w <;> simp [Except.map]

theorem findIdx_plain (p q : Value → Bool) (h : ∀ v, p v.plain = q v) :
    ∀ vs : List Value, findIdx p (vs.map Value.plain) = findIdx q vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, findIdx, h, findIdx_plain p q h vs]

theorem eraseIdx_plain : ∀ (vs : List Value) (i : Nat),
    (vs.map Value.plain).eraseIdx i = (vs.eraseIdx i).map Value.plain
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | v :: vs, i + 1 => by simp only [List.map_cons, List.eraseIdx, eraseIdx_plain vs i]

/-- An identity with its type, without the numbers in it. -/
def plainEntry (e : Name × Value) : Name × Value := (e.1, e.2.plain)

mutual
theorem entitiesIn_plain : ∀ (ls : List (Nat × REntity)) (vs : List Value),
    entitiesIn ls (vs.map Value.plain) = (entitiesIn ls vs).map plainEntry
  | [], _ => by simp [entitiesIn]
  | (f, e) :: rest, vs => by
    simp only [entitiesIn, List.map_append, getD_plain, items_plain]
    rw [itemsOf_plain e, entitiesIn_plain rest]
  termination_by ls => (sizeOf ls, 0)

theorem itemsOf_plain (e : REntity) : ∀ vs : List Value,
    itemsOf e (vs.map Value.plain) = (itemsOf e vs).map plainEntry
  | [] => by simp [itemsOf]
  | v :: vs => by
    simp only [itemsOf, List.map_cons, List.map_append, toEnt_plain, Ent.plain, getD_plain]
    rw [entitiesIn_plain e.lists, itemsOf_plain e vs]
    rfl
  termination_by vs => (sizeOf e, vs.length + 1)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ (REntity.sizeOf_lists e)
      | (apply Prod.Lex.right; simp)
end

theorem firstRepeat_plain : ∀ rest seen : List (Name × Value),
    firstRepeat (seen.map plainEntry) (rest.map plainEntry) =
      (firstRepeat seen rest).map Value.plain
  | [], _ => rfl
  | (n, k) :: rest, seen => by
    have h : (seen.map plainEntry).any (fun (m, j) => m == n && j.eq k.plain) =
        seen.any (fun (m, j) => m == n && j.eq k) := by
      simp only [List.any_map]
      congr 1
      funext e
      simp only [Function.comp, plainEntry, eq_plain]
    simp only [List.map_cons, plainEntry, firstRepeat, h]
    split
    · rfl
    · exact firstRepeat_plain rest ((n, k) :: seen)

theorem clash_plain (r : REntity) (vs : List Value) :
    clash r (vs.map Value.plain) = (clash r vs).map Value.plain := by
  unfold clash
  rw [entitiesIn_plain]
  exact firstRepeat_plain _ []

/-! ## The two ways of evaluating -/

/-- However much is kept already, `y` ends as `x` does: with the value `f`
makes of its own, or the same failure. -/
def Gives {α β : Type} (f : β → α) (x : Except Failure α) (y : Keeping β) : Prop :=
  ∀ held, (y held).map (fun r => f r.1) = x

theorem Gives.pure {α β : Type} {f : β → α} {a : α} {b : β} (h : f b = a) :
    Gives f (Pure.pure a) (Pure.pure b) := by
  intro held; subst h; rfl

theorem Gives.stop {α β : Type} {f : β → α} (e : Failure) :
    Gives f (stop e : Except Failure α) (Entia.Run.stop e : Keeping β) := fun _ => rfl

theorem Gives.worked {α β : Type} {f : β → α} {x : Except Failure α} {y : Except Failure β}
    (h : y.map f = x) : Gives f (Makes.worked x) (Makes.worked y : Keeping β) := by
  intro held; subst h; cases y <;> rfl

theorem Gives.bind {α β γ δ : Type} {f : β → α} {g : δ → γ} {x : Except Failure α} {y : Keeping β}
    {k : α → Except Failure γ} {l : β → Keeping δ} (hx : Gives f x y)
    (h : ∀ b, Gives g (k (f b)) (l b)) : Gives g (x >>= k) (y >>= l) := by
  intro held
  rw [← hx held]
  show (Except.bind (y held) fun r => l r.1 r.2).map _ = _
  cases y held with
  | error e => rfl
  | ok r => exact h r.1 r.2

theorem Gives.asked {α β : Type} {f : β → α} {x : Except Failure α} {y : Keeping β}
    (h : Gives f x y) : Gives (Except.map f) (Makes.asked x) (Makes.asked y) := by
  intro held
  rw [← h held]
  show Except.ok (((y held).map (·.1)).map f) = _
  cases y held <;> rfl

theorem Gives.made (v : Value) : Gives Value.plain (Makes.made v.plain) (Makes.made v) := by
  intro held
  show (Keeping.made v held).map _ = Except.ok v.plain
  unfold Keeping.made
  split <;> simp [Except.map]

theorem Gives.mapM {f g : Value → Value} {k : Value → Except Failure Value}
    {l : Value → Keeping Value} : ∀ vs : List Value, (∀ v ∈ vs, Gives g (k (f v)) (l v)) →
      Gives (List.map g) ((vs.map f).mapM k) (vs.mapM l)
  | [], _ => by simp only [List.map_nil, List.mapM_nil]; exact Gives.pure rfl
  | v :: vs, h => by
    simp only [List.map_cons, List.mapM_cons]
    exact Gives.bind (h v (by simp)) fun w =>
      Gives.bind (Gives.mapM vs fun v hv => h v (by simp [hv])) fun ws => Gives.pure rfl

/-- `Gives` for what is worked out from here without another evaluation. -/
macro "ends" : tactic =>
  `(tactic| first
    | exact Gives.stop _
    | exact Gives.pure rfl
    | exact Gives.pure (by simp [plainAll_map]))

section
variable {c : Nat → List Value → Except Failure Value} {k : Nat → List Value → Keeping Value}

mutual
/-- **An expression has one value**, whether what it makes is kept or not. -/
theorem eval_keeping (hc : ∀ i args, Gives Value.plain (c i (args.map Value.plain)) (k i args)) :
    ∀ (e : Expr) (P L : List Value),
      Gives Value.plain (eval c (P.map Value.plain) (L.map Value.plain) e) (eval k P L e)
  | .bool _, _, _ | .int _, _, _ | .text _, _, _ | .dec _, _, _ | .none, _, _ => by
    simp only [eval]; ends
  | .param p, P, L => by
    simp only [eval, List.getElem?_map]
    cases P[p]? <;> simp only [Option.map] <;> ends
  | .letVal p, P, L => by
    simp only [eval, List.getElem?_map]
    cases L[p]? <;> simp only [Option.map] <;> ends
  | .some e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    ends
  | .list es, P, L => by
    simp only [eval]
    exact Gives.bind (evalAll_keeping hc es P L) fun vs => by ends
  | .record n es, P, L => by
    simp only [eval]
    exact Gives.bind (evalAll_keeping hc es P L) fun vs => by ends
  | .call f es, P, L => by
    simp only [eval]
    exact Gives.bind (evalAll_keeping hc es P L) fun vs => hc f vs
  | .join es, P, L => by
    simp only [eval]
    refine Gives.bind (evalAll_keeping hc es P L) fun vs => ?_
    rw [joinTexts_plain]
    cases joinTexts vs <;> ends
  | .withFields e fs, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    simp only [plain_record]
    exact Gives.bind (evalFields_keeping hc fs P L) fun cs =>
      Gives.pure (by simp [replaceFields_plain])
  | .shape e n is, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i own
    simp only [plain_record, pickFields_plain]
    cases pickFields own is <;> simp only [Option.map] <;> ends
  | .field e f, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    · rename_i fs
      simp only [plain_record, List.getElem?_map]
      cases fs[f]? <;> simp only [Option.map] <;> ends
    · simp only [plain_entity, getD_plain]
      ends
  | .neg d e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases d <;> cases v <;> try exact Gives.stop _
    all_goals exact Gives.bind (f := id) (Gives.worked (by simp)) fun n => by ends
  | .arith op d a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases d <;> cases v <;> try exact Gives.stop _
    all_goals cases w <;> try exact Gives.stop _
    all_goals exact Gives.bind (f := id) (Gives.worked (by simp)) fun n => by ends
  | .order op d a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases d <;> cases v <;> try exact Gives.stop _
    all_goals cases w <;> try exact Gives.stop _
    · ends
    · exact Gives.bind (f := id) (Gives.worked (by simp)) fun n => by ends
  | .textBefore i a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases v <;> cases w <;> ends
  | .equal a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    exact Gives.pure (by simp [eq_plain])
  | .not e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .length e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .trim e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .count e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .isNone e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .itemAt a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases v <;> try exact Gives.stop _
    cases w <;> try exact Gives.stop _
    rename_i vs n
    simp only [plain_list, plain_int, List.getElem?_map]
    split
    · cases vs[n.toNat]? <;> simp only [Option.map] <;> ends
    · ends
  | .append a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    exact Gives.pure (by simp [items_plain])
  | .remainder a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases v <;> try exact Gives.stop _
    cases w <;> try exact Gives.stop _
    simp only [plain_int]
    split <;> ends
  | .isInt e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .toInt e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    simp only [plain_text]
    split <;> ends
  | .distinct r e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    simp only [toEnt_plain, Ent.plain, clash_plain]
    exact Gives.pure (by simp)
  | .held e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .orElse keep a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    · exact eval_keeping hc b P L
    · cases keep <;> ends
  | .inCase _ i n e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    ends
  | .isCase i e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> ends
  | .caseOf i e, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    simp only [plain_case]
    split <;> ends
  | .entity n es ds, P, L => by
    simp only [eval]
    exact Gives.bind (evalAll_keeping hc es P L) fun vs =>
      Gives.bind (evalDims_keeping hc ds P L) fun ws => by ends
  | .entityState e d, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    simp only [toEnt_plain, Ent.plain, stateOf, dim_plain]
    ends
  | .entityWith e fs, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    refine Gives.bind (evalFields_keeping hc fs P L) fun cs => ?_
    exact Gives.pure (by simp [toValue_plain, toEnt_plain, Ent.plain, replaceFields_plain])
  | .entityMove e d t es, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    refine Gives.bind (evalAll_keeping hc es P L) fun ws => ?_
    exact Gives.pure (by simp [toValue_plain, toEnt_plain, Ent.plain, List.map_set, plainDim])
  | .stateField e d t i, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    simp only [toEnt_plain, Ent.plain, dim_plain, plainDim, List.getElem?_map]
    split
    · cases (v.toEnt.dims.getD d (0, [])).2[i]? <;> simp only [Option.map] <;> ends
    · ends
  | .listFind a f b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    simp only [items_plain]
    rw [findIdx_plain _ (fun x => (x.part f).eq w) (fun x => by rw [part_plain, eq_plain])]
    ends
  | .listUpdate a b item, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases w <;> try exact Gives.stop _
    rename_i n
    simp only [plain_int, items_plain, List.getElem?_map]
    split
    · cases v.items[n.toNat]? with
      | none => ends
      | some x =>
        exact Gives.bind (eval_keeping hc item (x :: P) L) fun y =>
          Gives.pure (by simp [List.map_set])
    · ends
  | .listRemoveAt a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases w <;> try exact Gives.stop _
    exact Gives.pure (by simp [items_plain, eraseIdx_plain])
  | .listMap s t a item, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    simp only [items_plain]
    exact Gives.bind (Gives.mapM v.items fun x _ => eval_keeping hc item (x :: P) L) fun vs => by
      ends
  | .listAll a item, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    simp only [items_plain]
    exact Gives.bind (Gives.mapM v.items fun x _ => eval_keeping hc item (x :: P) L) fun vs =>
      Gives.worked (allTrue_plain vs).symm
  | .once t a item, P, L => by
    simp only [eval]
    exact Gives.bind (eval_keeping hc a P L) fun v => eval_keeping hc item (v :: P) L
  | .choose q a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc q P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i t
    cases t
    · exact eval_keeping hc b P L
    · exact eval_keeping hc a P L
  | .and a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i t
    cases t <;> try exact Gives.pure rfl
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases w <;> ends
  | .or a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i t
    cases t <;> try exact Gives.pure rfl
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases w <;> ends
  | .implies a b, P, L => by
    simp only [eval]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i t
    cases t <;> try exact Gives.pure rfl
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases w <;> ends

theorem evalAll_keeping
    (hc : ∀ i args, Gives Value.plain (c i (args.map Value.plain)) (k i args)) :
    ∀ (es : List Expr) (P L : List Value),
      Gives (List.map Value.plain) (evalAll c (P.map Value.plain) (L.map Value.plain) es)
        (evalAll k P L es)
  | [], _, _ => by simp only [evalAll]; ends
  | e :: es, P, L => by
    simp only [evalAll]
    exact Gives.bind (eval_keeping hc e P L) fun v =>
      Gives.bind (evalAll_keeping hc es P L) fun vs => by ends

theorem evalFields_keeping
    (hc : ∀ i args, Gives Value.plain (c i (args.map Value.plain)) (k i args)) :
    ∀ (fs : List (Nat × Expr)) (P L : List Value),
      Gives (List.map plainField) (evalFields c (P.map Value.plain) (L.map Value.plain) fs)
        (evalFields k P L fs)
  | [], _, _ => by simp only [evalFields]; ends
  | (i, e) :: fs, P, L => by
    simp only [evalFields]
    exact Gives.bind (eval_keeping hc e P L) fun v =>
      Gives.bind (evalFields_keeping hc fs P L) fun vs => by ends

theorem evalDims_keeping
    (hc : ∀ i args, Gives Value.plain (c i (args.map Value.plain)) (k i args)) :
    ∀ (ds : List (Nat × List Expr)) (P L : List Value),
      Gives (List.map plainDim) (evalDims c (P.map Value.plain) (L.map Value.plain) ds)
        (evalDims k P L ds)
  | [], _, _ => by simp only [evalDims]; ends
  | (s, es) :: ds, P, L => by
    simp only [evalDims]
    exact Gives.bind (evalAll_keeping hc es P L) fun vs =>
      Gives.bind (evalDims_keeping hc ds P L) fun ws => by ends
end

/-- How a block ended, without the numbers in the values. -/
def Flow.plain : Flow → Flow
  | .returned v => .returned v.plain
  | .next lets => .next (lets.map Value.plain)

theorem setSlot_plain (lets : List Value) (i : Nat) (v : Value) :
    setSlot (lets.map Value.plain) i v.plain = (setSlot lets i v).map Value.plain := by
  unfold setSlot
  simp only [List.length_map]
  split <;> simp [List.map_set]

theorem iterate_keeping {r : List Value → Int → Except Failure Flow}
    {q : List Value → Int → Keeping Flow}
    (h : ∀ lets i, Gives Flow.plain (r (lets.map Value.plain) i) (q lets i)) :
    ∀ (n : Nat) (i : Int) (lets : List Value),
      Gives Flow.plain (iterate r n i (lets.map Value.plain)) (iterate q n i lets)
  | 0, _, _ => by simp only [iterate]; exact Gives.pure rfl
  | n + 1, i, lets => by
    simp only [iterate]
    refine Gives.bind (h lets i) fun flow => ?_
    cases flow with
    | returned v => exact Gives.pure rfl
    | next lets => exact iterate_keeping h n (i + 1) lets

/-- **A block ends one way**, whether what it makes is kept or not. -/
theorem block_keeping (hc : ∀ i args, Gives Value.plain (c i (args.map Value.plain)) (k i args))
    (P : List Value) : ∀ (b : Block) (L : List Value),
      Gives Flow.plain (evalBlock c (P.map Value.plain) (L.map Value.plain) b)
        (evalBlock k P L b) := by
  intro b
  induction b with
  | done => intro L; simp only [evalBlock]; exact Gives.pure rfl
  | ret e =>
    intro L; simp only [evalBlock]
    exact Gives.bind (eval_keeping hc e P L) fun v => Gives.pure rfl
  | letS i e rest ih =>
    intro L; simp only [evalBlock]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    rw [setSlot_plain]
    exact ih _
  | check e rest ih =>
    intro L; simp only [evalBlock]
    refine Gives.bind (eval_keeping hc e P L).asked fun r => ?_
    cases r with
    | error f =>
      simp only [Except.map]
      split <;> exact Gives.stop _
    | ok v =>
      cases v <;> try exact Gives.stop _
      rename_i t
      cases t
      · exact Gives.stop _
      · exact ih L
  | ifS e a b rest iha ihb ihr =>
    intro L; simp only [evalBlock]
    refine Gives.bind (eval_keeping hc e P L) fun v => ?_
    cases v <;> try exact Gives.stop _
    rename_i t
    cases t
    · refine Gives.bind (ihb L) fun flow => ?_
      cases flow with
      | returned v => exact Gives.pure rfl
      | next lets => exact ihr lets
    · refine Gives.bind (iha L) fun flow => ?_
      cases flow with
      | returned v => exact Gives.pure rfl
      | next lets => exact ihr lets
  | loop i a b body rest ihb ihr =>
    intro L; simp only [evalBlock]
    refine Gives.bind (eval_keeping hc a P L) fun v => ?_
    refine Gives.bind (eval_keeping hc b P L) fun w => ?_
    cases v <;> try exact Gives.stop _
    cases w <;> try exact Gives.stop _
    refine Gives.bind (iterate_keeping (fun lets j => ?_) _ _ L) fun flow => ?_
    · have := ihb (setSlot lets i (.int j))
      rwa [← setSlot_plain] at this
    · cases flow with
      | returned v => exact Gives.pure rfl
      | next lets => exact ihr lets
  | _ => intros; simp only [evalBlock]; exact Gives.stop _

end

/-- **A function gives one value**, whether what it makes is kept or not:
what a run computes, with the numbers of the aggregates it made taken off, is
the value the theorems about functions are about. -/
theorem callFn_keeping (fns : List RFunction) : ∀ (depth i : Nat) (args : List Value),
    Gives Value.plain (callFn fns depth i (args.map Value.plain)) (callFn fns depth i args)
  | 0, _, _ => Gives.stop _
  | depth + 1, i, args => by
    simp only [callFn]
    cases fns[i]? with
    | none => exact Gives.stop _
    | some f =>
      refine Gives.bind (f := Value.plain) ?_ fun v => ?_
      · unfold runBody
        refine Gives.bind (block_keeping (callFn_keeping fns depth) args f.body []) fun flow => ?_
        cases flow with
        | returned v => exact Gives.pure rfl
        | next => exact Gives.stop _
      · split
        · exact Gives.made v
        · exact Gives.pure rfl

/-- What a constructor gives is kept as it is, after what was made before,
under the number it has from then on. -/
theorem made_new (n : Name) (fs : List Value) (ds : List DimVal) (held : Held) :
    ∃ v, Keeping.made (.entity n fs ds) held = .ok (v, held.push (some v)) ∧
      v.toEnt.holder = .run (held.size + 1) ∧ (held.push (some v))[held.size]? = some (some v) :=
  ⟨.entity n fs ds (.run (held.size + 1)), rfl, rfl, by simp⟩

end Entia.Run
