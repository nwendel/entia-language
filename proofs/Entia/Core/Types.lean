import Entia.Core.Expr

/-!
# Typing rules and type soundness (SPEC.md §7.17.5, §12.8, PLAN.md 0.6, 1.7)

The typing rules of the run form of functions (`Entia.Run.Expr`,
`Entia.Run.Block`), and the theorem that they are sound for the reference
evaluator (`Entia.Run.eval`, `evalBlock`, `callFn`): **a well-typed program
never gets stuck**. Running a well-typed function on arguments of its
parameter types either gives a value of its result type or fails with one
of three failures, and never with `Stuck`:

- `Overflow`: a number left the range of `Int` or of `Decimal` (§12.8);
- `TooDeep`: calls nested deeper than `callDepth` (§12.8);
- `Unproved`: a rule the prover proves, not the types: `remainder(a, b)`
  with `b <= 0`, `toInt` of a text that is not a whole number, what a
  `none` holds (§7.26.7, §7.27). The prover refuses a program where one
  could happen (`E0311`); that it is right to is VC soundness
  (VERIFICATION.md §7), not this file.

Type soundness is stated here in the big-step form that fits a
definitional interpreter: progress (no `Stuck`) and preservation (the value
has the type) in one theorem, for every expression (`eval_sound`), block
(`block_sound`), call (`call_sound`) and whole run (`run_sound`).

TRUSTED DEFINITIONS: `Env`, `HasTy`, `Ctx`, `Picks`, `ExprTy`, `BlockTy`,
`Returns`, `FnTy`, `ProgramTy`, `Allowed`. They are the typing rules of
§7.17.5 and the guarantee; review them like spec text. Everything else here
is proof.
-/

namespace Entia.Types
open Entia.Core Entia.Run

/-! ## Types of values -/

/-- The declarations types refer to: the field types of every value (and
shape, SPEC §7.18) by name, and the parameter and result types of every
function of the program by its index. -/
structure Env where
  fields : Name → Option (List Ty)
  /-- The types of the cases of every choice, by name (SPEC §7.29). -/
  cases : Name → Option (List Ty)
  /-- The field types of every entity, by name (SPEC §7.45.8). -/
  entities : Name → Option (List Ty) := fun _ => none
  /-- Per entity, by name: for each of its dimensions, for each state of
  it, the types of that state's fields (SPEC §7.12.5). -/
  states : Name → List (List (List Ty)) := fun _ => []
  sigs : List (List Ty × Ty)

mutual
/-- A value has a type. A `Date` and an `Instant` are their text in the run
form (SPEC §7.16.3: a String literal fits them when it is one, which the
checker checks, `E0245`). An entity has the types of its fields, and in
every dimension it is in one of its states, whose fields have their types. -/
inductive HasTy (env : Env) : Value → Ty → Prop
  | bool (b : Bool) : HasTy env (.bool b) .bool
  | int (n : Int) : HasTy env (.int n) .int
  | text (s : String) : HasTy env (.text s) .string
  | date (s : String) : HasTy env (.text s) .date
  | instant (s : String) : HasTy env (.text s) .instant
  | dec (digits : String) : HasTy env (.dec digits) .decimal
  | none (t : Ty) : HasTy env .none (.option t)
  | some {v : Value} {t : Ty} : HasTy env v t → HasTy env (.some v) (.option t)
  | list {vs : List Value} {t : Ty} : HasTyAll env vs t → HasTy env (.list vs) (.list t)
  | record {n : Name} {vs : List Value} {ts : List Ty} :
      env.fields n = some ts → HasTys env vs ts → HasTy env (.record n vs) (.valueRef n)
  | entity {n : Name} {vs : List Value} {ds : List DimVal} {ts : List Ty} {holder : Holder} :
      env.entities n = some ts → HasTys env vs ts → DimsTy env ds (env.states n) →
      HasTy env (.entity n vs ds holder) (.entityRef n)
  /-- A choice holding one of its cases, a value of that case's type. -/
  | case {c n : Name} {i : Nat} {v : Value} {cts : List Ty} {t : Ty} :
      env.cases c = some cts → cts[i]? = some t → HasTy env v t →
      HasTy env (.case n i v) (.choice c)

/-- Every value of a list has the type. -/
inductive HasTyAll (env : Env) : List Value → Ty → Prop
  | nil (t : Ty) : HasTyAll env [] t
  | cons {v : Value} {vs : List Value} {t : Ty} :
      HasTy env v t → HasTyAll env vs t → HasTyAll env (v :: vs) t

/-- The values have the types, one by one. -/
inductive HasTys (env : Env) : List Value → List Ty → Prop
  | nil : HasTys env [] []
  | cons {v : Value} {vs : List Value} {t : Ty} {ts : List Ty} :
      HasTy env v t → HasTys env vs ts → HasTys env (v :: vs) (t :: ts)

/-- Each dimension is in one of its states and holds that state's fields. -/
inductive DimsTy (env : Env) : List DimVal → List (List (List Ty)) → Prop
  | nil : DimsTy env [] []
  | cons {s : Nat} {held : List Value} {ds : List DimVal} {states : List (List Ty)}
      {hts : List Ty} {rest : List (List (List Ty))} :
      states[s]? = some hts → HasTys env held hts → DimsTy env ds rest →
      DimsTy env ((s, held) :: ds) (states :: rest)
end

/-- An item of a list of a type has the type. -/
theorem HasTyAll.get {env : Env} {t : Ty} :
    ∀ {vs : List Value} {k : Nat} {v : Value}, HasTyAll env vs t → vs[k]? = some v → HasTy env v t
  | _ :: _, 0, _, .cons hv _, h => by simp at h; exact h ▸ hv
  | _ :: _, _ + 1, _, .cons _ hvs, h => by simp at h; exact HasTyAll.get hvs h

/-- A list of a type with an item made another of the type. -/
theorem HasTyAll.set {env : Env} {t : Ty} {v : Value} (hv : HasTy env v t) :
    ∀ {vs : List Value}, HasTyAll env vs t → ∀ k, HasTyAll env (vs.set k v) t
  | [], _, _ => .nil t
  | _ :: _, .cons _ hvs, 0 => .cons hv hvs
  | _ :: _, .cons hw hvs, k + 1 => .cons hw (HasTyAll.set hv hvs k)

/-- A list of a type with one more item of the type. -/
theorem HasTyAll.append {env : Env} {t : Ty} {v : Value} (hv : HasTy env v t) :
    ∀ {vs : List Value}, HasTyAll env vs t → HasTyAll env (vs ++ [v]) t
  | [], _ => .cons hv (.nil t)
  | _ :: _, .cons hw hvs => .cons hw (HasTyAll.append hv hvs)

/-! ## Typing rules of expressions (SPEC §7.17.5) -/

/-- What an expression sees: the types of the parameters, and the type of
every let slot (a slot has one type; a `var` keeps it). -/
structure Ctx where
  params : List Ty
  slots : Nat → Option Ty

/-- The field types `picked` are the fields `indices` of `fields`: a shape's
fields read from the value it is taken of (SPEC §7.18). -/
inductive Picks (fields : List Ty) : List Nat → List Ty → Prop
  | nil : Picks fields [] []
  | cons {i : Nat} {is : List Nat} {t : Ty} {ts : List Ty} :
      fields[i]? = some t → Picks fields is ts → Picks fields (i :: is) (t :: ts)

/-- `D` with slot `k` added. -/
def ext (D : Nat → Prop) (k : Nat) : Nat → Prop := fun j => D j ∨ j = k

mutual
/-- An expression has a type, where `D` holds of the let slots that are
set on every path to it (a let is read only after it is written). -/
inductive ExprTy (env : Env) : Ctx → (Nat → Prop) → Expr → Ty → Prop
  | bool {Γ : Ctx} {D : Nat → Prop} (b : Bool) : ExprTy env Γ D (.bool b) .bool
  | int {Γ : Ctx} {D : Nat → Prop} (n : Int) : ExprTy env Γ D (.int n) .int
  | text {Γ : Ctx} {D : Nat → Prop} (s : String) : ExprTy env Γ D (.text s) .string
  | date {Γ : Ctx} {D : Nat → Prop} (s : String) : ExprTy env Γ D (.text s) .date
  | instant {Γ : Ctx} {D : Nat → Prop} (s : String) : ExprTy env Γ D (.text s) .instant
  | dec {Γ : Ctx} {D : Nat → Prop} (digits : String) : ExprTy env Γ D (.dec digits) .decimal
  | none {Γ : Ctx} {D : Nat → Prop} (t : Ty) : ExprTy env Γ D .none (.option t)
  | some {Γ : Ctx} {D : Nat → Prop} {e : Expr} {t : Ty} : ExprTy env Γ D e t → ExprTy env Γ D (.some e) (.option t)
  | list {Γ : Ctx} {D : Nat → Prop} {items : List Expr} {t : Ty} :
      ExprsAll env Γ D items t → ExprTy env Γ D (.list items) (.list t)
  | record {Γ : Ctx} {D : Nat → Prop} {n : Name} {fs : List Expr} {ts : List Ty} :
      env.fields n = some ts → ExprsTy env Γ D fs ts → ExprTy env Γ D (.record n fs) (.valueRef n)
  | withFields {Γ : Ctx} {D : Nat → Prop} {base : Expr} {n : Name} {ts : List Ty} {fs : List (Nat × Expr)} :
      ExprTy env Γ D base (.valueRef n) → env.fields n = some ts → FieldsTy env Γ D ts fs →
      ExprTy env Γ D (.withFields base fs) (.valueRef n)
  | shape {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n s : Name} {ts sts : List Ty} {indices : List Nat} :
      ExprTy env Γ D of (.valueRef n) → env.fields n = some ts → env.fields s = some sts →
      Picks ts indices sts → ExprTy env Γ D (.shape of s indices) (.valueRef s)
  | field {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {ts : List Ty} {i : Nat} {t : Ty} :
      ExprTy env Γ D of (.valueRef n) → env.fields n = some ts → ts[i]? = some t →
      ExprTy env Γ D (.field of i) t
  /-- A field of an entity (SPEC §7.45.8). -/
  | entityField {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {ts : List Ty} {i : Nat} {t : Ty} :
      ExprTy env Γ D of (.entityRef n) → env.entities n = some ts → ts[i]? = some t →
      ExprTy env Γ D (.field of i) t
  /-- The state of an entity in one dimension, a number (SPEC §7.7). -/
  | entityState {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {d : Nat} :
      ExprTy env Γ D of (.entityRef n) → ExprTy env Γ D (.entityState of d) .int
  /-- A new entity: its fields, and in every dimension a state with that
  state's fields (SPEC §7.12.4). -/
  | entity {Γ : Ctx} {D : Nat → Prop} {n : Name} {ts : List Ty} {fs : List Expr} {ds : List Expr} :
      env.entities n = some ts → ExprsTy env Γ D fs ts → StartsTy env Γ D ds (env.states n) →
      ExprTy env Γ D (.entity n fs ds) (.entityRef n)
  /-- An entity with fields set (SPEC §7.12.11). -/
  | entityWith {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {ts : List Ty} {fs : List (Nat × Expr)} :
      ExprTy env Γ D of (.entityRef n) → env.entities n = some ts → FieldsTy env Γ D ts fs →
      ExprTy env Γ D (.entityWith of fs) (.entityRef n)
  /-- An entity moved to a state, with every field of that state (SPEC §7.12.5). -/
  | entityMove {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {d t : Nat} {states : List (List Ty)} {hts : List Ty}
      {fs : List Expr} :
      ExprTy env Γ D of (.entityRef n) → (env.states n)[d]? = some states →
      states[t]? = some hts → ExprsTy env Γ D fs hts →
      ExprTy env Γ D (.entityMove of d t fs) (.entityRef n)
  /-- A field of a state; that the entity is in the state is the state
  checker's (`Unproved` otherwise). -/
  | stateField {Γ : Ctx} {D : Nat → Prop} {of : Expr} {n : Name} {d s i : Nat} {states : List (List Ty)} {hts : List Ty}
      {t : Ty} :
      ExprTy env Γ D of (.entityRef n) → (env.states n)[d]? = some states →
      states[s]? = some hts → hts[i]? = some t → ExprTy env Γ D (.stateField of d s i) t
  | listFind {Γ : Ctx} {D : Nat → Prop} {e key : Expr} {f : Option Nat} {t k : Ty} :
      ExprTy env Γ D e (.list t) → ExprTy env Γ D key k → ExprTy env Γ D (.listFind e f key) .int
  /-- A list with the entity at a position made into `item`, which reads it
  as parameter 0. -/
  | listUpdate {Γ : Ctx} {D : Nat → Prop} {e position item : Expr} {t : Ty} :
      ExprTy env Γ D e (.list t) → ExprTy env Γ D position .int →
      ExprTy env { Γ with params := t :: Γ.params } D item t →
      ExprTy env Γ D (.listUpdate e position item) (.list t)
  | listRemoveAt {Γ : Ctx} {D : Nat → Prop} {e position : Expr} {t : Ty} :
      ExprTy env Γ D e (.list t) → ExprTy env Γ D position .int →
      ExprTy env Γ D (.listRemoveAt e position) (.list t)
  /-- A list with every item, of type `s`, made one of type `t` by `item`,
  which reads it as parameter 0: a list where a list of a wider type is
  expected (SPEC §7.63.4). -/
  | listMap {Γ : Ctx} {D : Nat → Prop} {e item : Expr} {s t : Ty} :
      ExprTy env Γ D e (.list s) → ExprTy env { Γ with params := s :: Γ.params } D item t →
      ExprTy env Γ D (.listMap s t e item) (.list t)
  /-- Whether `item`, which reads it as parameter 0, is true of every item: an
  invariant of the entities in a list, after a called action (SPEC §7.13.5). -/
  | listAll {Γ : Ctx} {D : Nat → Prop} {e item : Expr} {s : Ty} :
      ExprTy env Γ D e (.list s) → ExprTy env { Γ with params := s :: Γ.params } D item .bool →
      ExprTy env Γ D (.listAll e item) .bool
  /-- A value worked out once, which `item` reads as parameter 0. -/
  | once {Γ : Ctx} {D : Nat → Prop} {e item : Expr} {s t : Ty} :
      ExprTy env Γ D e s → ExprTy env { Γ with params := s :: Γ.params } D item t →
      ExprTy env Γ D (.once s e item) t
  | choose {Γ : Ctx} {D : Nat → Prop} {c thn els : Expr} {t : Ty} :
      ExprTy env Γ D c .bool → ExprTy env Γ D thn t → ExprTy env Γ D els t →
      ExprTy env Γ D (.choose c thn els) t
  | param {Γ : Ctx} {D : Nat → Prop} {p : Nat} {t : Ty} : Γ.params[p]? = some t → ExprTy env Γ D (.param p) t
  | letVal {Γ : Ctx} {D : Nat → Prop} {k : Nat} {t : Ty} : D k → Γ.slots k = some t → ExprTy env Γ D (.letVal k) t
  | call {Γ : Ctx} {D : Nat → Prop} {f : Nat} {args : List Expr} {ps : List Ty} {r : Ty} :
      env.sigs[f]? = some (ps, r) → ExprsTy env Γ D args ps → ExprTy env Γ D (.call f args) r
  | negInt {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .int → ExprTy env Γ D (.neg false e) .int
  | negDec {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .decimal → ExprTy env Γ D (.neg true e) .decimal
  | arithInt {Γ : Ctx} {D : Nat → Prop} {op : ArithOp} {l r : Expr} :
      ExprTy env Γ D l .int → ExprTy env Γ D r .int → ExprTy env Γ D (.arith op false l r) .int
  | arithDec {Γ : Ctx} {D : Nat → Prop} {op : ArithOp} {l r : Expr} :
      ExprTy env Γ D l .decimal → ExprTy env Γ D r .decimal →
      ExprTy env Γ D (.arith op true l r) .decimal
  | orderInt {Γ : Ctx} {D : Nat → Prop} {op : OrderOp} {l r : Expr} :
      ExprTy env Γ D l .int → ExprTy env Γ D r .int → ExprTy env Γ D (.order op false l r) .bool
  | orderDec {Γ : Ctx} {D : Nat → Prop} {op : OrderOp} {l r : Expr} :
      ExprTy env Γ D l .decimal → ExprTy env Γ D r .decimal →
      ExprTy env Γ D (.order op true l r) .bool
  | textBefore {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .string → ExprTy env Γ D r .string →
      ExprTy env Γ D (.textBefore false l r) .bool
  | dateBefore {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .date → ExprTy env Γ D r .date →
      ExprTy env Γ D (.textBefore false l r) .bool
  | instantBefore {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .instant → ExprTy env Γ D r .instant →
      ExprTy env Γ D (.textBefore true l r) .bool
  | equal {Γ : Ctx} {D : Nat → Prop} {l r : Expr} {t : Ty} :
      ExprTy env Γ D l t → ExprTy env Γ D r t → ExprTy env Γ D (.equal l r) .bool
  | not {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .bool → ExprTy env Γ D (.not e) .bool
  | length {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .string → ExprTy env Γ D (.length e) .int
  | trim {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .string → ExprTy env Γ D (.trim e) .string
  /-- `count`, `at` and `append` of a list (SPEC §7.40). -/
  | count {Γ : Ctx} {D : Nat → Prop} {e : Expr} {t : Ty} : ExprTy env Γ D e (.list t) → ExprTy env Γ D (.count e) .int
  | itemAt {Γ : Ctx} {D : Nat → Prop} {e p : Expr} {t : Ty} :
      ExprTy env Γ D e (.list t) → ExprTy env Γ D p .int → ExprTy env Γ D (.itemAt e p) t
  | append {Γ : Ctx} {D : Nat → Prop} {e i : Expr} {t : Ty} :
      ExprTy env Γ D e (.list t) → ExprTy env Γ D i t → ExprTy env Γ D (.append e i) (.list t)
  | and {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .bool → ExprTy env Γ D r .bool → ExprTy env Γ D (.and l r) .bool
  | or {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .bool → ExprTy env Γ D r .bool → ExprTy env Γ D (.or l r) .bool
  | implies {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .bool → ExprTy env Γ D r .bool → ExprTy env Γ D (.implies l r) .bool
  | remainder {Γ : Ctx} {D : Nat → Prop} {l r : Expr} :
      ExprTy env Γ D l .int → ExprTy env Γ D r .int → ExprTy env Γ D (.remainder l r) .int
  | isInt {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .string → ExprTy env Γ D (.isInt e) .bool
  | toInt {Γ : Ctx} {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e .string → ExprTy env Γ D (.toInt e) .int
  | isNone {Γ : Ctx} {D : Nat → Prop} {e : Expr} {t : Ty} : ExprTy env Γ D e (.option t) → ExprTy env Γ D (.isNone e) .bool
  | distinct {Γ : Ctx} {D : Nat → Prop} {r : REntity} {e : Expr} {n : Name} : ExprTy env Γ D e (.entityRef n) → ExprTy env Γ D (.distinct r e) .bool
  | held {Γ : Ctx} {D : Nat → Prop} {e : Expr} {t : Ty} : ExprTy env Γ D e (.option t) → ExprTy env Γ D (.held e) t
  /-- `option else fallback` (SPEC §7.27.8). -/
  | orElse {Γ : Ctx} {D : Nat → Prop} {e d : Expr} {t : Ty} :
      ExprTy env Γ D e (.option t) → ExprTy env Γ D d t → ExprTy env Γ D (.orElse false e d) t
  | orElseKeep {Γ : Ctx} {D : Nat → Prop} {e d : Expr} {t : Ty} :
      ExprTy env Γ D e (.option t) → ExprTy env Γ D d (.option t) →
      ExprTy env Γ D (.orElse true e d) (.option t)
  /-- A case where its choice is expected (SPEC §7.29.4). -/
  | inCase {Γ : Ctx} {D : Nat → Prop} {c n : Name} {i : Nat} {e : Expr} {cts : List Ty} {t : Ty} :
      env.cases c = some cts → cts[i]? = some t → ExprTy env Γ D e t →
      ExprTy env Γ D (.inCase c i n e) (.choice c)
  /-- Whether a choice holds its case `i`: the test of a `when` arm. -/
  | isCase {Γ : Ctx} {D : Nat → Prop} {c : Name} {i : Nat} {e : Expr} :
      ExprTy env Γ D e (.choice c) → ExprTy env Γ D (.isCase i e) .bool
  /-- What a choice holds as its case `i`, in the arm of that case
  (SPEC §7.29.5); that it holds that case is a fact of the path, like
  `held` after `is none`. -/
  | caseOf {Γ : Ctx} {D : Nat → Prop} {c : Name} {i : Nat} {e : Expr} {cts : List Ty} {t : Ty} :
      ExprTy env Γ D e (.choice c) → env.cases c = some cts → cts[i]? = some t →
      ExprTy env Γ D (.caseOf i e) t
  /-- A text with expressions inside (SPEC §7.30.3): every part is one word;
  the whole is a `String`. -/
  | join {Γ : Ctx} {D : Nat → Prop} {parts : List Expr} {ts : List Ty} :
      ExprsTy env Γ D parts ts → (∀ t ∈ ts, oneWord t = true) →
      ExprTy env Γ D (.join parts) .string

/-- Every expression of a list literal has the type. -/
inductive ExprsAll (env : Env) : Ctx → (Nat → Prop) → List Expr → Ty → Prop
  | nil {Γ : Ctx} {D : Nat → Prop} (t : Ty) : ExprsAll env Γ D [] t
  | cons {Γ : Ctx} {D : Nat → Prop} {e : Expr} {es : List Expr} {t : Ty} :
      ExprTy env Γ D e t → ExprsAll env Γ D es t → ExprsAll env Γ D (e :: es) t

/-- The expressions have the types, one by one (fields of a record, arguments
of a call). -/
inductive ExprsTy (env : Env) : Ctx → (Nat → Prop) → List Expr → List Ty → Prop
  | nil {Γ : Ctx} {D : Nat → Prop} : ExprsTy env Γ D [] []
  | cons {Γ : Ctx} {D : Nat → Prop} {e : Expr} {es : List Expr} {t : Ty} {ts : List Ty} :
      ExprTy env Γ D e t → ExprsTy env Γ D es ts → ExprsTy env Γ D (e :: es) (t :: ts)

/-- The changes of a `with`: each names a field of `ts` and has its type. -/
inductive FieldsTy (env : Env) : Ctx → (Nat → Prop) →
    List Ty → List (Nat × Expr) → Prop
  | nil {Γ : Ctx} {D : Nat → Prop} : FieldsTy env Γ D ts []
  | cons {Γ : Ctx} {D : Nat → Prop} {i : Nat} {e : Expr} {rest : List (Nat × Expr)} {t : Ty} :
      ts[i]? = some t → ExprTy env Γ D e t → FieldsTy env Γ D ts rest →
      FieldsTy env Γ D ts ((i, e) :: rest)

/-- A start state is one of `states`, with that state's fields, or a choice
between such. -/
inductive StateTy (env : Env) : Ctx → (Nat → Prop) → Expr → List (List Ty) → Prop
  | state {Γ : Ctx} {D : Nat → Prop} {c n m : Name} {s : Nat} {es : List Expr} {states : List (List Ty)}
      {hts : List Ty} :
      states[s]? = some hts → ExprsTy env Γ D es hts → StateTy env Γ D (.inCase c s n (.record m es)) states
  | choose {Γ : Ctx} {D : Nat → Prop} {c thn els : Expr} {states : List (List Ty)} :
      ExprTy env Γ D c .bool → StateTy env Γ D thn states → StateTy env Γ D els states →
      StateTy env Γ D (.choose c thn els) states

/-- Each dimension starts in one of its states. -/
inductive StartsTy (env : Env) : Ctx → (Nat → Prop) →
    List Expr → List (List (List Ty)) → Prop
  | nil {Γ : Ctx} {D : Nat → Prop} : StartsTy env Γ D [] []
  | cons {Γ : Ctx} {D : Nat → Prop} {e : Expr} {ds : List Expr} {states : List (List Ty)}
      {rest : List (List (List Ty))} :
      StateTy env Γ D e states → StartsTy env Γ D ds rest → StartsTy env Γ D (e :: ds) (states :: rest)
end

/-! ## Typing rules of a function's body (SPEC §7.17.2) -/

/-- A block of a function's body is well-typed: its `return`s have the
result type `R`, its lets and assignments have the type of their slot, a
condition is a `Bool`, the ends of a loop are `Int`s. A slot written in a
block is readable in the rest of that block only. The operations of effects
have no rule: a function has none (SPEC §7.26.4). -/
inductive BlockTy (env : Env) (Γ : Ctx) (R : Ty) : (Nat → Prop) → Block → Prop
  | done {D : Nat → Prop} : BlockTy env Γ R D .done
  | ret {D : Nat → Prop} {e : Expr} : ExprTy env Γ D e R → BlockTy env Γ R D (.ret e)
  | letS {D : Nat → Prop} {k : Nat} {e : Expr} {t : Ty} {rest : Block} :
      ExprTy env Γ D e t → Γ.slots k = some t → BlockTy env Γ R (ext D k) rest →
      BlockTy env Γ R D (.letS k e rest)
  | check {D : Nat → Prop} {cond : Expr} {rest : Block} :
      ExprTy env Γ D cond .bool → BlockTy env Γ R D rest → BlockTy env Γ R D (.check cond rest)
  | ifS {D : Nat → Prop} {c : Expr} {thn els rest : Block} :
      ExprTy env Γ D c .bool → BlockTy env Γ R D thn → BlockTy env Γ R D els →
      BlockTy env Γ R D rest → BlockTy env Γ R D (.ifS c thn els rest)
  | loop {D : Nat → Prop} {k : Nat} {a b : Expr} {body rest : Block} :
      ExprTy env Γ D a .int → ExprTy env Γ D b .int → Γ.slots k = some .int →
      BlockTy env Γ R (ext D k) body → BlockTy env Γ R D rest →
      BlockTy env Γ R D (.loop k a b body rest)

/-- A block returns on every path (SPEC §7.17.2: a function's body ends
with `return`, or with an `if` whose every branch returns). -/
inductive Returns : Block → Prop
  | ret (e : Expr) : Returns (.ret e)
  | letS {k : Nat} {e : Expr} {rest : Block} : Returns rest → Returns (.letS k e rest)
  | check {cond : Expr} {rest : Block} : Returns rest → Returns (.check cond rest)
  | ifBoth {c : Expr} {thn els rest : Block} :
      Returns thn → Returns els → Returns (.ifS c thn els rest)
  | ifRest {c : Expr} {thn els rest : Block} : Returns rest → Returns (.ifS c thn els rest)
  /-- `if true`: the last arm of a `when` (`matchS`), whose case is the one
  left when the others were tested. -/
  | ifTrue {thn els rest : Block} : Returns thn → Returns (.ifS (.bool true) thn els rest)
  | loop {k : Nat} {a b : Expr} {body rest : Block} : Returns rest → Returns (.loop k a b body rest)

/-- The body of a function, an action, a constructor or a deletion is
well-typed for its signature: read with the parameter types and some type
for each let slot, and no slot set yet, it is well-typed and returns on
every path. -/
def FnTy (env : Env) (sig : List Ty × Ty) (f : RFunction) : Prop :=
  ∃ slots : Nat → Option Ty,
    BlockTy env ⟨sig.1, slots⟩ sig.2 (fun _ => False) f.body ∧ Returns f.body

/-- A program is well-typed: one signature per function, and every function
well-typed for its signature. -/
def ProgramTy (env : Env) (fns : List RFunction) : Prop :=
  fns.length = env.sigs.length ∧
    ∀ (i : Nat) (f : RFunction) (sig : List Ty × Ty),
      fns[i]? = some f → env.sigs[i]? = some sig → FnTy env sig f

/-! ## The guarantee -/

/-- The failures a well-typed program may end with: never `Stuck`. -/
def Allowed (f : Failure) : Prop := f = overflow ∨ f = tooDeep ∨ f = unproved ∨ f = unchecked

/-- A result is safe: a success satisfying `P`, or an allowed failure. -/
def Safe {α : Type} (P : α → Prop) : Except Failure α → Prop
  | .ok a => P a
  | .error f => Allowed f

theorem stuck_not_allowed : ¬ Allowed stuck := by
  intro h
  rcases h with h | h | h | h <;>
    have := congrArg Failure.name h <;>
    simp [stuck, overflow, tooDeep, unproved, unchecked] at this

/-- A safe result is never `Stuck`. -/
theorem Safe.not_stuck {α : Type} {P : α → Prop} {x : Except Failure α} (h : Safe P x) :
    x ≠ .error stuck := by
  intro e; subst e; exact stuck_not_allowed h

theorem Safe.ok {α : Type} {P : α → Prop} {a : α} (h : P a) : Safe P (.ok a) := h

theorem Safe.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Safe P (Pure.pure a) := h

theorem Safe.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Except Failure α}
    {g : α → Except Failure β} (hx : Safe P x) (hg : ∀ a, P a → Safe Q (g a)) :
    Safe Q (x >>= g) := by
  cases x with
  | error f => exact hx
  | ok a => exact hg a hx

/-- `Safe.bind`, also telling the continuation which success it got. -/
theorem Safe.bind' {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Except Failure α}
    {g : α → Except Failure β} (hx : Safe P x) (hg : ∀ a, x = .ok a → P a → Safe Q (g a)) :
    Safe Q (x >>= g) := by
  cases x with
  | error f => exact hx
  | ok a => exact hg a rfl hx

theorem Safe.mono {α : Type} {P Q : α → Prop} {x : Except Failure α} (hx : Safe P x)
    (h : ∀ a, P a → Q a) : Safe Q x := by
  cases x with
  | error f => exact hx
  | ok a => exact h a hx

/-- Every item of a list of a type, made one of another type, gives a list of
that type. -/
theorem Safe.mapM {env : Env} {s t : Ty} {f : Value → Except Failure Value}
    (hf : ∀ v, HasTy env v s → Safe (HasTy env · t) (f v)) :
    ∀ {vs : List Value}, HasTyAll env vs s → Safe (HasTyAll env · t) (vs.mapM f)
  | [], _ => by simp only [List.mapM_nil]; exact Safe.pure (.nil t)
  | v :: _, .cons hv hvs => by
    simp only [List.mapM_cons]
    exact Safe.bind (hf v hv) fun _ hw => Safe.bind (Safe.mapM hf hvs) fun _ hws =>
      Safe.pure (.cons hw hws)

/-- Whether all of some `Bool`s are true is a `Bool`. -/
theorem allTrue_bool {env : Env} :
    ∀ {vs : List Value}, HasTyAll env vs .bool → ∃ b, allTrue vs = .ok (.bool b)
  | [], _ => ⟨true, rfl⟩
  | _ :: _, .cons hv hvs => by
    obtain ⟨c, hc⟩ := allTrue_bool hvs
    cases hv with
    | bool b => exact ⟨b && c, by simp [allTrue, hc]⟩

theorem Safe.overflow {α : Type} {P : α → Prop} : Safe P (.error overflow : Except Failure α) :=
  Or.inl rfl

theorem Safe.unproved {α : Type} {P : α → Prop} : Safe P (.error unproved : Except Failure α) :=
  Or.inr (Or.inr (Or.inl rfl))

theorem checked_safe (n : Int) : Safe (fun _ => True) (checked n) := by
  unfold checked; split
  · exact trivial
  · exact Safe.overflow

theorem intArith_safe (op : ArithOp) (a b : Int) : Safe (fun _ => True) (intArith op a b) :=
  checked_safe _

theorem decAligned_safe (a b : String) : Safe (fun _ => True) (decAligned a b) := by
  unfold decAligned
  exact Safe.bind (checked_safe _) fun _ _ => Safe.bind (checked_safe _) fun _ _ =>
    Safe.bind (checked_safe _) fun _ _ => Safe.bind (checked_safe _) fun _ _ => trivial

theorem decArith_safe (op : ArithOp) (a b : String) : Safe (fun _ => True) (decArith op a b) := by
  unfold decArith
  split
  · exact Safe.bind (checked_safe _) fun _ _ => Safe.bind (checked_safe _) fun _ _ =>
      Safe.bind (checked_safe _) fun _ _ => trivial
  · exact Safe.bind (decAligned_safe _ _) fun _ _ => Safe.bind (checked_safe _) fun _ _ => trivial

theorem decNeg_safe (a : String) : Safe (fun _ => True) (decNeg a) := by
  unfold decNeg
  exact Safe.bind (checked_safe _) fun _ _ => Safe.bind (checked_safe _) fun _ _ => trivial

theorem decOrder_safe (op : OrderOp) (a b : String) : Safe (fun _ => True) (decOrder op a b) := by
  unfold decOrder
  exact Safe.bind (decAligned_safe _ _) fun _ _ => trivial

/-! ## Lists of values -/

theorem HasTys.get {env : Env} : ∀ {vs : List Value} {ts : List Ty}, HasTys env vs ts →
    ∀ {i : Nat} {t : Ty}, ts[i]? = some t → ∃ v, vs[i]? = some v ∧ HasTy env v t
  | _, _, .nil, _, _, hi => by simp at hi
  | _, _, .cons hv _, 0, _, hi => by simp at hi; subst hi; exact ⟨_, rfl, hv⟩
  | _, _, .cons _ hs, i + 1, _, hi => by simpa using HasTys.get hs (i := i) (by simpa using hi)

theorem HasTys.set {env : Env} : ∀ {vs : List Value} {ts : List Ty}, HasTys env vs ts →
    ∀ {i : Nat} {t : Ty} {v : Value}, ts[i]? = some t → HasTy env v t →
      HasTys env (vs.set i v) ts
  | _, _, .nil, _, _, _, hi, _ => by simp at hi
  | _, _, .cons _ hs, 0, _, _, hi, hnew => by simp at hi; subst hi; exact .cons hnew hs
  | _, _, .cons hv hs, i + 1, _, _, hi, hnew =>
    .cons hv (HasTys.set hs (i := i) (by simpa using hi) hnew)

/-- What a dimension of a typed entity holds. -/
theorem DimsTy.get {env : Env} : ∀ {ds : List DimVal} {sss : List (List (List Ty))},
    DimsTy env ds sss → ∀ {d : Nat} {ss : List (List Ty)}, sss[d]? = some ss →
      ∃ s held hts, ds[d]? = some (s, held) ∧ ss[s]? = some hts ∧ HasTys env held hts
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hs hh _, 0, _, h => by simp at h; subst h; exact ⟨_, _, _, rfl, hs, hh⟩
  | _, _, .cons _ _ hr, d + 1, _, h => by simpa using DimsTy.get hr (d := d) (by simpa using h)

theorem DimsTy.set {env : Env} : ∀ {ds : List DimVal} {sss : List (List (List Ty))},
    DimsTy env ds sss → ∀ {d t : Nat} {ss : List (List Ty)} {hts : List Ty} {held : List Value},
      sss[d]? = some ss → ss[t]? = some hts → HasTys env held hts →
      DimsTy env (ds.set d (t, held)) sss
  | _, _, .nil, _, _, _, _, _, h, _, _ => by simp at h
  | _, _, .cons _ _ hr, 0, _, _, _, _, h, ht, hh => by
    simp at h; subst h; exact .cons ht hh hr
  | _, _, .cons hs hh' hr, d + 1, _, _, _, _, h, ht, hh =>
    .cons hs hh' (DimsTy.set hr (d := d) (by simpa using h) ht hh)

/-- A list of a type without one of its items. -/
theorem HasTyAll.eraseIdx {env : Env} {t : Ty} :
    ∀ {vs : List Value} (i : Nat), HasTyAll env vs t → HasTyAll env (vs.eraseIdx i) t
  | [], _, h => by simpa using h
  | _ :: _, 0, .cons _ hvs => by simpa using hvs
  | _ :: _, i + 1, .cons hv hvs => by simpa using HasTyAll.cons hv (HasTyAll.eraseIdx i hvs)

/-- The values a `with` puts in: each names a field and has its type. -/
def ChangesTy (env : Env) (ts : List Ty) (changes : List (Nat × Value)) : Prop :=
  ∀ c ∈ changes, ∃ t, ts[c.1]? = some t ∧ HasTy env c.2 t

theorem replaceFields_ty {env : Env} {ts : List Ty} :
    ∀ {old : List Value} {changes : List (Nat × Value)},
      HasTys env old ts → ChangesTy env ts changes → HasTys env (replaceFields old changes) ts
  | _, [], h, _ => h
  | _, (i, v) :: rest, h, hc => by
    obtain ⟨t, hi, hv⟩ := hc (i, v) (by simp)
    simp only [replaceFields]
    exact replaceFields_ty (h.set hi hv) (fun c hm => hc c (by simp [hm]))

theorem pickFields_ty {env : Env} {vs : List Value} {ts : List Ty} (h : HasTys env vs ts) :
    ∀ {indices : List Nat} {sts : List Ty}, Picks ts indices sts →
      ∃ picked, pickFields vs indices = some picked ∧ HasTys env picked sts := by
  intro indices sts hp
  induction hp with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hi _ ih =>
    obtain ⟨v, hv, hvt⟩ := h.get hi
    obtain ⟨picked, hpk, hpt⟩ := ih
    exact ⟨v :: picked, by simp [pickFields, hv, hpk], .cons hvt hpt⟩

/-! ## Expressions -/

/-- The let slots agree with the context on every slot of `D`. -/
def LetsOk (env : Env) (Γ : Ctx) (D : Nat → Prop) (lets : List Value) : Prop :=
  ∀ k t, D k → Γ.slots k = some t → ∃ v, lets[k]? = some v ∧ HasTy env v t

theorem LetsOk.ext_weaken {env : Env} {Γ : Ctx} {D : Nat → Prop} {k : Nat} {lets : List Value}
    (h : LetsOk env Γ (ext D k) lets) : LetsOk env Γ D lets :=
  fun j t hj hs => h j t (Or.inl hj) hs

theorem setSlot_other (lets : List Value) (k j : Nat) (v : Value) (hj : j < lets.length)
    (hne : j ≠ k) : (setSlot lets k v)[j]? = lets[j]? := by
  unfold setSlot
  split
  · exact List.getElem?_set_ne (Ne.symm hne)
  · simp [List.getElem?_append_left hj]

theorem LetsOk.set {env : Env} {Γ : Ctx} {D : Nat → Prop} {lets : List Value} {k : Nat}
    {t : Ty} {v : Value} (h : LetsOk env Γ D lets) (hk : Γ.slots k = some t)
    (hv : HasTy env v t) : LetsOk env Γ (ext D k) (setSlot lets k v) := by
  intro j u hj hs
  by_cases e : j = k
  · subst e
    rw [hk] at hs; cases hs
    exact ⟨v, slot_read lets j v, hv⟩
  · rcases hj with hj | hj
    · obtain ⟨w, hw, hwt⟩ := h j u hj hs
      have hlt : j < lets.length := by
        rcases Nat.lt_or_ge j lets.length with l | l
        · exact l
        · simp [List.getElem?_eq_none l] at hw
      exact ⟨w, by rw [setSlot_other lets k j v hlt e]; exact hw, hwt⟩
    · exact absurd hj e

/-- The calls an expression makes answer as their function's signature says. -/
def CallOk (env : Env) (call : Nat → List Value → Except Failure Value) : Prop :=
  ∀ (f : Nat) (ps : List Ty) (r : Ty) (args : List Value),
    env.sigs[f]? = some (ps, r) → HasTys env args ps → Safe (HasTy env · r) (call f args)

section
variable {env : Env} {Γ : Ctx} {D : Nat → Prop} {call : Nat → List Value → Except Failure Value}
  {params lets : List Value}

theorem param_ty (hp : HasTys env params Γ.params) {p : Nat} {t : Ty}
    (h : Γ.params[p]? = some t) : ∃ v, params[p]? = some v ∧ HasTy env v t :=
  hp.get h

/-- The parts of a text with expressions inside, each one word, always
have a text (`joinTexts` never answers `none` on them). -/
theorem joinTexts_some {env : Env} : ∀ {vs : List Value} {ts : List Ty}, HasTys env vs ts →
    (∀ t ∈ ts, oneWord t = true) → ∃ cs, joinTexts vs = some cs
  | _, _, .nil, _ => ⟨[], rfl⟩
  | _, _, .cons (t := t) hv hs, hp => by
    obtain ⟨b, hb⟩ := joinTexts_some hs fun u hu => hp u (List.mem_cons_of_mem _ hu)
    have ht : oneWord t = true := hp t List.mem_cons_self
    cases t <;> simp only [oneWord, Bool.false_eq_true] at ht <;> cases hv <;> simp only [joinTexts, partText, hb] <;>
      exact ⟨_, rfl⟩

mutual
/-- **Type soundness of expressions**: a well-typed expression, with
parameters and let slots of their types and calls that keep their
signatures, gives a value of its type or fails with an allowed failure,
never `Stuck`. -/
theorem eval_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {e : Expr} {t : Ty} :
    ExprTy env Γ D e t → Safe (HasTy env · t) (eval call params lets e)
  | .bool b => by simp only [eval]; exact .bool b
  | .int n => by simp only [eval]; exact .int n
  | .text s => by simp only [eval]; exact .text s
  | .date s => by simp only [eval]; exact .date s
  | .instant s => by simp only [eval]; exact .instant s
  | .dec d => by simp only [eval]; exact .dec d
  | .none t => by simp only [eval]; exact .none t
  | .some h => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl h) fun v hv => HasTy.some hv
  | .list h => by
    simp only [eval]
    exact Safe.bind (evalAll_sound hc hp hl h) fun vs hvs => HasTy.list hvs
  | .record hn h => by
    simp only [eval]
    exact Safe.bind (evalTys_sound hc hp hl h) fun vs hvs => HasTy.record hn hvs
  | .withFields hb hn hf => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hb) fun v hv => ?_
    cases hv with
    | record hn' hvs =>
      rw [hn] at hn'; cases hn'
      exact Safe.bind (evalFields_sound hc hp hl hf) fun cs hcs =>
        HasTy.record hn (replaceFields_ty hvs hcs)
  | .shape ho hn hs hpk => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    cases hv with
    | record hn' hvs =>
      rw [hn] at hn'; cases hn'
      obtain ⟨picked, hpick, hpt⟩ := pickFields_ty hvs hpk
      simp only [hpick]
      exact HasTy.record hs hpt
  | .field ho hn hi => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    cases hv with
    | record hn' hvs =>
      rw [hn] at hn'; cases hn'
      obtain ⟨w, hw, hwt⟩ := hvs.get hi
      simp only [hw]
      exact hwt
  | .entityField ho hn hi => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    cases hv with
    | entity hn' hvs =>
      rw [hn] at hn'; cases hn'
      obtain ⟨w, hw, hwt⟩ := hvs.get hi
      simp only [List.getD_eq_getElem?_getD, hw]
      exact hwt
  | .entityState ho => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl ho) fun _ _ => HasTy.int _
  | .entity hn hf hd => by
    simp only [eval]
    exact Safe.bind (evalTys_sound hc hp hl hf) fun vs hvs =>
      Safe.bind (evalStarts_sound hc hp hl hd) fun ds hds => HasTy.entity hn hvs hds
  | .entityWith ho hn hf => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    refine Safe.bind (evalFields_sound hc hp hl hf) fun cs hcs => ?_
    cases hv with
    | entity hn' hvs hds =>
      rw [hn] at hn'; cases hn'
      exact HasTy.entity hn (replaceFields_ty hvs hcs) hds
  | .entityMove ho hd ht hf => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    refine Safe.bind (evalTys_sound hc hp hl hf) fun held hheld => ?_
    cases hv with
    | entity hn' hvs hds => exact HasTy.entity hn' hvs (hds.set hd ht hheld)
  | .stateField ho hd hs hi => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl ho) fun v hv => ?_
    cases hv with
    | entity hn' hvs hds =>
      obtain ⟨s', held, hts', hget, hs', hheld⟩ := hds.get hd
      simp only [Value.toEnt, List.getD_eq_getElem?_getD, hget, Option.getD_some]
      split
      · rename_i heq
        rw [beq_iff_eq] at heq
        subst heq
        rw [hs] at hs'; cases hs'
        obtain ⟨w, hw, hwt⟩ := hheld.get hi
        simp only [hw]
        exact hwt
      · exact Safe.unproved
  | .listFind he hk => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl he) fun _ _ =>
      Safe.bind (eval_sound hc hp hl hk) fun _ _ => HasTy.int _
  | .listUpdate he hpos hitem => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    refine Safe.bind (eval_sound hc hp hl hpos) fun p hp' => ?_
    cases hp'
    cases hv with
    | list hvs =>
      simp only [Value.items]
      split
      · split
        · rename_i x hx
          refine Safe.bind (eval_sound (Γ := { Γ with params := _ :: Γ.params }) hc
            (.cons (hvs.get hx) hp) hl hitem) fun w hw => ?_
          exact HasTy.list (HasTyAll.set hw hvs _)
        · exact Safe.unproved
      · exact Safe.unproved
  | .listRemoveAt he hpos => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    refine Safe.bind (eval_sound hc hp hl hpos) fun p hp' => ?_
    cases hp'
    cases hv with
    | list hvs => exact HasTy.list (hvs.eraseIdx _)
  | .listMap he hitem => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    cases hv with
    | list hvs =>
      exact Safe.bind (Safe.mapM (fun x hx =>
        eval_sound (Γ := { Γ with params := _ :: Γ.params }) hc (.cons hx hp) hl hitem) hvs)
        fun ws hws => HasTy.list hws
  | .listAll he hitem => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    cases hv with
    | list hvs =>
      refine Safe.bind (Safe.mapM (fun x hx =>
        eval_sound (Γ := { Γ with params := _ :: Γ.params }) hc (.cons hx hp) hl hitem) hvs)
        fun ws hws => ?_
      obtain ⟨b, hb⟩ := allTrue_bool hws
      rw [hb]
      exact HasTy.bool b
  | .once he hitem => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl he) fun v hv =>
      eval_sound (Γ := { Γ with params := _ :: Γ.params }) hc (.cons hv hp) hl hitem
  | .choose hcnd ht he => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hcnd) fun v hv => ?_
    cases hv with
    | bool b => cases b <;> simp only
                · exact eval_sound hc hp hl he
                · exact eval_sound hc hp hl ht
  | .param h => by
    obtain ⟨v, hv, hvt⟩ := param_ty hp h
    simp only [eval, hv]
    exact hvt
  | .letVal hk hs => by
    obtain ⟨v, hv, hvt⟩ := hl _ _ hk hs
    simp only [eval, hv]
    exact hvt
  | .call hf ha => by
    simp only [eval]
    exact Safe.bind (evalTys_sound hc hp hl ha) fun args hargs => hc _ _ _ _ hf hargs
  | .negInt h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | int n => exact Safe.bind (checked_safe _) fun _ _ => HasTy.int _
  | .negDec h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | dec d => exact Safe.bind (decNeg_safe _) fun _ _ => HasTy.dec _
  | .arithInt hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact Safe.bind (intArith_safe _ _ _) fun _ _ => HasTy.int _
  | .arithDec hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact Safe.bind (decArith_safe _ _ _) fun _ _ => HasTy.dec _
  | .orderInt hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact HasTy.bool _
  | .orderDec hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact Safe.bind (decOrder_safe _ _ _) fun _ _ => HasTy.bool _
  | .textBefore hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact HasTy.bool _
  | .dateBefore hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact HasTy.bool _
  | .instantBefore hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha; cases hb
    exact HasTy.bool _
  | .equal hl' hr => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl hl') fun a _ =>
      Safe.bind (eval_sound hc hp hl hr) fun b _ => HasTy.bool _
  | .not h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv; exact HasTy.bool _
  | .length h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv; exact HasTy.int _
  | .trim h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv; exact HasTy.text _
  | .count h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv; exact HasTy.int _
  | .itemAt h hpos => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    refine Safe.bind (eval_sound hc hp hl hpos) fun p hp' => ?_
    cases hv with
    | list hvs =>
      cases hp' with
      | int n =>
        by_cases h1 : 0 ≤ n
        · simp only [if_pos h1]
          cases hi : (_ : List Value)[n.toNat]? with
          | some v => exact HasTyAll.get hvs hi
          | none => exact Safe.unproved
        · simp only [if_neg h1]; exact Safe.unproved
  | .append h hitem => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    refine Safe.bind (eval_sound hc hp hl hitem) fun i hi => ?_
    cases hv with
    | list hvs => exact HasTy.list (HasTyAll.append hi hvs)
  | .and hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    cases ha with
    | bool b =>
      cases b
      · exact HasTy.bool _
      · refine Safe.bind (eval_sound hc hp hl hr) fun c hc' => ?_
        cases hc'; exact HasTy.bool _
  | .or hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    cases ha with
    | bool b =>
      cases b
      · refine Safe.bind (eval_sound hc hp hl hr) fun c hc' => ?_
        cases hc'; exact HasTy.bool _
      · exact HasTy.bool _
  | .implies hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    cases ha with
    | bool b =>
      cases b
      · exact HasTy.bool _
      · refine Safe.bind (eval_sound hc hp hl hr) fun c hc' => ?_
        cases hc'; exact HasTy.bool _
  | .remainder hl' hr => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hl') fun a ha => ?_
    refine Safe.bind (eval_sound hc hp hl hr) fun b hb => ?_
    cases ha with
    | int a =>
      cases hb with
      | int b =>
        by_cases h0 : 0 < b
        · simp only [if_pos h0]; exact HasTy.int _
        · simp only [if_neg h0]; exact Safe.unproved
  | .isInt h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv; exact HasTy.bool _
  | .toInt h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | text s =>
      cases hr : Entia.Text.readInt s.toList with
      | some n => simp only [hr]; exact HasTy.int _
      | none => simp only [hr]; exact Safe.unproved
  | .isNone h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv
    · exact HasTy.bool _
    · exact HasTy.bool _
  | .distinct h => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl h) fun v _ => HasTy.bool _
  | .held h => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | none => exact Safe.unproved
    | some hw => exact hw
  | .orElse h hd => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | none => exact eval_sound hc hp hl hd
    | some hw => exact hw
  | .orElseKeep h hd => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv => ?_
    cases hv with
    | none => exact eval_sound hc hp hl hd
    | some hw => exact HasTy.some hw
  | .inCase hc' hi he => by
    simp only [eval]
    exact Safe.bind (eval_sound hc hp hl he) fun v hv => HasTy.case hc' hi hv
  | .isCase he => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    cases hv; exact HasTy.bool _
  | .caseOf he hc' hi => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    cases hv with
    | case hc2 hi2 hw =>
      rw [hc'] at hc2; cases hc2
      dsimp only
      split
      · rename_i heq
        have := beq_iff_eq.mp heq; subst this
        rw [hi] at hi2; cases hi2
        exact hw
      · exact Safe.unproved
  | .join hs hpr => by
    simp only [eval]
    refine Safe.bind (evalTys_sound hc hp hl hs) fun vs hvs => ?_
    obtain ⟨cs, hcs⟩ := joinTexts_some hvs hpr
    rw [hcs]
    exact HasTy.text _

theorem evalAll_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {es : List Expr} {t : Ty} :
    ExprsAll env Γ D es t → Safe (HasTyAll env · t) (evalAll call params lets es)
  | .nil t => by simp only [evalAll]; exact HasTyAll.nil t
  | .cons h hs => by
    simp only [evalAll]
    exact Safe.bind (eval_sound hc hp hl h) fun v hv =>
      Safe.bind (evalAll_sound hc hp hl hs) fun vs hvs => HasTyAll.cons hv hvs

theorem evalTys_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {es : List Expr} {ts : List Ty} :
    ExprsTy env Γ D es ts → Safe (HasTys env · ts) (evalAll call params lets es)
  | .nil => by simp only [evalAll]; exact HasTys.nil
  | .cons h hs => by
    simp only [evalAll]
    exact Safe.bind (eval_sound hc hp hl h) fun v hv =>
      Safe.bind (evalTys_sound hc hp hl hs) fun vs hvs => HasTys.cons hv hvs

theorem evalFields_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {ts : List Ty} {fs : List (Nat × Expr)} :
    FieldsTy env Γ D ts fs → Safe (ChangesTy env ts) (evalFields call params lets fs)
  | .nil => by simp only [evalFields]; intro c hm; simp at hm
  | .cons hi h hs => by
    simp only [evalFields]
    refine Safe.bind (eval_sound hc hp hl h) fun v hv =>
      Safe.bind (evalFields_sound hc hp hl hs) fun cs hcs => ?_
    intro c hm
    simp at hm
    rcases hm with e | hm
    · subst e; exact ⟨_, hi, hv⟩
    · exact hcs c hm

theorem evalState_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {e : Expr} {states : List (List Ty)} :
    StateTy env Γ D e states → Safe (fun v => ∃ hts, states[v.state.1]? = some hts ∧ HasTys env v.state.2 hts)
      (eval call params lets e)
  | .state (m := m) (hts := hts) hs h => by
    simp only [eval]
    refine Safe.bind (P := fun v => ∃ held, v = .record m held ∧ HasTys env held hts)
      (Safe.bind (evalTys_sound hc hp hl h) fun vs hvs => ⟨vs, rfl, hvs⟩) fun v hv => ?_
    obtain ⟨held, hv, hheld⟩ := hv
    subst hv
    exact ⟨hts, hs, hheld⟩
  | .choose hcnd ht he => by
    simp only [eval]
    refine Safe.bind (eval_sound hc hp hl hcnd) fun v hv => ?_
    cases hv with
    | bool b =>
      cases b
      · exact evalState_sound hc hp hl he
      · exact evalState_sound hc hp hl ht

theorem evalStarts_sound {Γ : Ctx} {params : List Value} (hc : CallOk env call) (hp : HasTys env params Γ.params)
    (hl : LetsOk env Γ D lets) {ds : List Expr} {states : List (List (List Ty))} :
    StartsTy env Γ D ds states →
      Safe (fun vs => DimsTy env (vs.map Value.state) states) (evalAll call params lets ds)
  | .nil => by simp only [evalAll]; exact DimsTy.nil
  | .cons h hds => by
    simp only [evalAll]
    exact Safe.bind (evalState_sound hc hp hl h) fun v ⟨_, hs, hvs⟩ =>
      Safe.bind (evalStarts_sound hc hp hl hds) fun ds hds => DimsTy.cons hs hvs hds
end

end

/-! ## Blocks -/

/-- How a block of a function may end, when it is well-typed: it returned a
value of the result type, or it reached its end with let slots that agree
with the context on `D`, which a block that returns on every path never
does (`ret`). -/
def FlowOk (env : Env) (Γ : Ctx) (R : Ty) (D : Nat → Prop) (ret : Prop) : Flow → Prop
  | .returned v => HasTy env v R
  | .next lets => LetsOk env Γ D lets ∧ ¬ ret

section
variable {env : Env} {Γ : Ctx} {R : Ty}
  {call : Nat → List Value → Except Failure Value} {params : List Value}

theorem iterate_sound {D : Nat → Prop} {round : List Value → Int → Except Failure Flow}
    (hr : ∀ lets i, LetsOk env Γ D lets → Safe (FlowOk env Γ R D False) (round lets i)) :
    ∀ (n : Nat) (i : Int) (lets : List Value), LetsOk env Γ D lets →
      Safe (FlowOk env Γ R D False) (iterate round n i lets)
  | 0, _, _, h => by simp only [iterate]; exact ⟨h, id⟩
  | n + 1, i, lets, h => by
    simp only [iterate]
    refine Safe.bind (hr lets i h) fun fl hfl => ?_
    cases fl with
    | returned v => exact hfl
    | next l => exact iterate_sound hr n (i + 1) l hfl.1

/-- **Type soundness of blocks**: a well-typed block, run with let slots
that agree with the context, returns a value of the result type or reaches
its end with let slots that still agree, never the end when it returns on
every path; or it fails with an allowed failure, never `Stuck`. -/
theorem block_sound (hc : CallOk env call) (hp : HasTys env params Γ.params)
    {D : Nat → Prop} {b : Block} (hb : BlockTy env Γ R D b) :
    ∀ {lets : List Value}, LetsOk env Γ D lets →
      Safe (FlowOk env Γ R D (Returns b)) (evalBlock call params lets b) := by
  induction hb with
  | done =>
    intro lets hl
    simp only [evalBlock]
    exact ⟨hl, fun r => by cases r⟩
  | ret he =>
    intro lets hl
    simp only [evalBlock]
    exact Safe.bind (eval_sound hc hp hl he) fun v hv => hv
  | letS he hk _ ih =>
    intro lets hl
    simp only [evalBlock]
    refine Safe.bind (eval_sound hc hp hl he) fun v hv => ?_
    refine Safe.mono (ih (hl.set hk hv)) fun fl h => ?_
    cases fl with
    | returned w => exact h
    | next l => exact ⟨h.1.ext_weaken, fun r => h.2 (by cases r with | letS r => exact r)⟩
  | check hcnd _ ih =>
    intro lets hl
    simp only [evalBlock, bind, Except.bind]
    have hs := eval_sound hc hp hl hcnd
    split
    · refine Safe.mono (ih hl) fun fl h => ?_
      cases fl with
      | returned w => exact h
      | next l => exact ⟨h.1, fun r => h.2 (by cases r with | check r => exact r)⟩
    · exact Safe.unproved
    · rename_i v ht hf he
      rw [he] at hs
      cases hs with
      | bool b => cases b <;> contradiction
    · rename_i f he
      rw [he] at hs
      split
      · have hr := ih hl
        split
        · rename_i g hg
          rw [hg] at hr
          split
          · exact hr
          · exact .inr (.inr (.inr rfl))
        · exact .inr (.inr (.inr rfl))
      · exact hs
  | ifS hcnd _ _ _ iht ihe ihr =>
    intro lets hl
    simp only [evalBlock]
    refine Safe.bind' (eval_sound hc hp hl hcnd) fun v hev hv => ?_
    cases hv with
    | bool bv =>
      cases bv
      · refine Safe.bind (ihe hl) fun fl h => ?_
        cases fl with
        | returned w => exact h
        | next l =>
          refine Safe.mono (ihr h.1) fun fl' h' => ?_
          cases fl' with
          | returned w => exact h'
          | next l' =>
            refine ⟨h'.1, fun r => ?_⟩
            cases r with
            | ifBoth _ re => exact h.2 re
            | ifRest rr => exact h'.2 rr
            | ifTrue _ => simp [eval, pure, Except.pure] at hev
      · refine Safe.bind (iht hl) fun fl h => ?_
        cases fl with
        | returned w => exact h
        | next l =>
          refine Safe.mono (ihr h.1) fun fl' h' => ?_
          cases fl' with
          | returned w => exact h'
          | next l' =>
            refine ⟨h'.1, fun r => ?_⟩
            cases r with
            | ifBoth rt _ => exact h.2 rt
            | ifRest rr => exact h'.2 rr
            | ifTrue rt => exact h.2 rt
  | loop ha hb' hk _ _ ihb ihr =>
    intro lets hl
    simp only [evalBlock]
    refine Safe.bind (eval_sound hc hp hl ha) fun x hx => ?_
    refine Safe.bind (eval_sound hc hp hl hb') fun y hy => ?_
    cases hx with
    | int x =>
      cases hy with
      | int y =>
        have hround : ∀ lets i, LetsOk env Γ _ lets →
            Safe (FlowOk env Γ R _ False) (evalBlock call params (setSlot lets _ (.int i)) _) :=
          fun lets i h => Safe.mono (ihb (h.set hk (HasTy.int i))) fun fl h' => by
            cases fl with
            | returned w => exact h'
            | next l => exact ⟨h'.1.ext_weaken, id⟩
        refine Safe.bind (iterate_sound hround _ _ _ hl) fun fl h => ?_
        cases fl with
        | returned w => exact h
        | next l =>
          refine Safe.mono (ihr h.1) fun fl' h' => ?_
          cases fl' with
          | returned w => exact h'
          | next l' => exact ⟨h'.1, fun r => by cases r with | loop rr => exact h'.2 rr⟩

end

/-! ## Functions and programs -/

/-- A well-typed body, on arguments of its parameter types, gives a value
of its result type or an allowed failure. -/
theorem runBody_sound {env : Env} {call : Nat → List Value → Except Failure Value}
    {f : RFunction} {ps : List Ty} {r : Ty} {args : List Value}
    (hc : CallOk env call) (hf : FnTy env (ps, r) f) (ha : HasTys env args ps) :
    Safe (HasTy env · r) (Entia.Run.runBody call f args) := by
  obtain ⟨slots, hb, hr⟩ := hf
  have hl : LetsOk env ⟨ps, slots⟩ (fun _ => False) [] := fun _ _ h => h.elim
  unfold Entia.Run.runBody
  refine Safe.bind (block_sound hc ha hb hl) fun fl h => ?_
  cases fl with
  | returned v => exact h
  | next l => exact absurd hr h.2

/-- **Type soundness of calls**: in a well-typed program, every call at any
depth keeps its function's signature. -/
theorem call_sound {env : Env} {fns : List RFunction} (hprog : ProgramTy env fns) :
    ∀ depth : Nat, CallOk env (callFn fns depth)
  | 0 => fun _ _ _ _ _ _ => by simp only [callFn]; exact Or.inr (Or.inl rfl)
  | depth + 1 => fun i ps r args hs ha => by
    rw [callFn_succ]
    have hlt : i < env.sigs.length := (List.getElem?_eq_some_iff.mp hs).1
    cases hfn : fns[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hfn
      have := hprog.1
      omega
    | some fn =>
      exact runBody_sound (call_sound hprog depth) (hprog.2 i fn (ps, r) hfn hs) ha

/-- **Type soundness** (PLAN.md 0.6): in a well-typed program, calling a
function on arguments of its parameter types, with any depth allowed for
calls, either gives a value of its result type, or fails with `Overflow`,
`TooDeep` or `Unproved`. It never gets stuck: progress and preservation in
one, for the big-step reference evaluator. -/
theorem type_soundness {env : Env} {fns : List RFunction} (hprog : ProgramTy env fns)
    (depth i : Nat) {ps : List Ty} {r : Ty} {args : List Value}
    (hs : env.sigs[i]? = some (ps, r)) (ha : HasTys env args ps) :
    (∃ v, (callFn fns depth i args : Except Failure Value) = .ok v ∧ HasTy env v r) ∨
      (∃ f, (callFn fns depth i args : Except Failure Value) = .error f ∧ Allowed f) := by
  have h := call_sound hprog depth i ps r args hs ha
  revert h
  cases (callFn fns depth i args : Except Failure Value) with
  | ok v => exact fun h => Or.inl ⟨v, rfl, h⟩
  | error f => exact fun h => Or.inr ⟨f, rfl, h⟩

/-- Running a well-typed function without parameters (`entia run`, SPEC
§12.8) gives a value of its result type or an allowed failure. -/
theorem run_sound {env : Env} {fns : List RFunction} (hprog : ProgramTy env fns) {i : Nat}
    {r : Ty} (hs : env.sigs[i]? = some ([], r)) :
    Safe (HasTy env · r) (runFunction fns i) :=
  call_sound hprog callDepth i [] r [] hs .nil

/-- A well-typed program never gets stuck. -/
theorem never_stuck {env : Env} {fns : List RFunction} (hprog : ProgramTy env fns)
    (depth i : Nat) {ps : List Ty} {r : Ty} {args : List Value}
    (hs : env.sigs[i]? = some (ps, r)) (ha : HasTys env args ps) :
    (callFn fns depth i args : Except Failure Value) ≠ .error stuck :=
  (call_sound hprog depth i ps r args hs ha).not_stuck

end Entia.Types

/-! ## A type checker for the run form, proved to follow the rules

`checkProgram` decides, for a run form as the Rust front end prints it
(each function's parameter, result and let-slot types, §11.3), that the
program is well-typed; `checkProgram_sound` proves that it then is
(`ProgramTy`), so `type_soundness` applies to it. The reference executor
runs it on every run form it gets with `--audit`, so the conformance
suite checks that what the Rust checker accepts is well-typed by these
rules. -/

namespace Entia.Types
open Entia.Core Entia.Run

/-- What an expected type says about the type of what an option holds. -/
def unOption : Option Ty → Option Ty
  | some (.option t) => some t
  | _ => none

/-- What an expected type says about the element type of a list. -/
def unList : Option Ty → Option Ty
  | some (.list t) => some t
  | _ => none

def picks (ts : List Ty) : List Nat → List Ty → Bool
  | [], [] => true
  | i :: is, t :: rest => decide (ts[i]? = some t) && picks ts is rest
  | _, _ => false

section
variable (env : Env) (d : Nat → Bool)

mutual
/-- The type of an expression; `exp` is the type the place expects, used
only for `none`, `[]` and what they are inside. -/
def infer (Γ : Ctx) : Expr → Option Ty → Option Ty
  | .bool _, _ => some .bool
  | .int _, _ => some .int
  | .text _, exp => match exp with
    | some .date => some .date
    | some .instant => some .instant
    | _ => some .string
  | .dec _, _ => some .decimal
  | .none, exp => match exp with
    | some (.option t) => some (.option t)
    | _ => none
  | .some e, exp => (infer Γ e (unOption exp)).map .option
  | .list items, exp => (allTy Γ items (unList exp)).map .list
  | .record n fs, _ =>
    match env.fields n with
    | some ts => if tysOk Γ fs ts then some (.valueRef n) else none
    | none => none
  | .withFields base fs, _ =>
    match infer Γ base none with
    | some (.valueRef n) =>
      match env.fields n with
      | some ts => if fieldsOk Γ ts fs then some (.valueRef n) else none
      | none => none
    | _ => none
  | .shape of s indices, _ =>
    match infer Γ of none with
    | some (.valueRef n) =>
      match env.fields n, env.fields s with
      | some ts, some sts => if picks ts indices sts then some (.valueRef s) else none
      | _, _ => none
    | _ => none
  | .field of i, _ =>
    match infer Γ of none with
    | some (.valueRef n) =>
      match env.fields n with
      | some ts => ts[i]?
      | none => none
    | some (.entityRef n) =>
      match env.entities n with
      | some ts => ts[i]?
      | none => none
    | _ => none
  | .param p, _ => Γ.params[p]?
  | .letVal k, _ => if d k then Γ.slots k else none
  | .call f args, _ =>
    match env.sigs[f]? with
    | some (ps, r) => if tysOk Γ args ps then some r else none
    | none => none
  | .neg false e, _ => if infer Γ e (some .int) = some .int then some .int else none
  | .neg true e, _ => if infer Γ e (some .decimal) = some .decimal then some .decimal else none
  | .arith _ false l r, _ =>
    if infer Γ l (some .int) = some .int ∧ infer Γ r (some .int) = some .int then some .int else none
  | .arith _ true l r, _ =>
    if infer Γ l (some .decimal) = some .decimal ∧ infer Γ r (some .decimal) = some .decimal then
      some .decimal
    else none
  | .order _ false l r, _ =>
    if infer Γ l (some .int) = some .int ∧ infer Γ r (some .int) = some .int then some .bool else none
  | .order _ true l r, _ =>
    if infer Γ l (some .decimal) = some .decimal ∧ infer Γ r (some .decimal) = some .decimal then
      some .bool
    else none
  | .textBefore i l r, _ =>
    if i = false ∧ infer Γ l (some .string) = some .string ∧
        infer Γ r (some .string) = some .string then some .bool
    else if i = false ∧ infer Γ l (some .date) = some .date ∧
        infer Γ r (some .date) = some .date then some .bool
    else if i = true ∧ infer Γ l (some .instant) = some .instant ∧
        infer Γ r (some .instant) = some .instant then some .bool
    else none
  | .equal l r, _ =>
    match infer Γ l none with
    | some t => if infer Γ r (some t) = some t then some .bool else none
    | none =>
      match infer Γ r none with
      | some t => if infer Γ l (some t) = some t then some .bool else none
      | none => none
  | .not e, _ => if infer Γ e (some .bool) = some .bool then some .bool else none
  | .length e, _ => if infer Γ e (some .string) = some .string then some .int else none
  | .trim e, _ => if infer Γ e (some .string) = some .string then some .string else none
  | .count e, _ =>
    match infer Γ e none with
    | some (.list _) => some .int
    | _ => none
  | .itemAt e p, exp =>
    match infer Γ e (exp.map .list) with
    | some (.list t) => if infer Γ p (some .int) = some .int then some t else none
    | _ => none
  | .append e i, exp =>
    match infer Γ e exp with
    | some (.list t) => if infer Γ i (some t) = some t then some (.list t) else none
    | some _ => none
    -- The list alone does not say it (`[] |> append(n)`): the item does.
    | none =>
      match infer Γ i none with
      | some t => if infer Γ e (some (.list t)) = some (.list t) then some (.list t) else none
      | none => none
  | .and l r, _ =>
    if infer Γ l (some .bool) = some .bool ∧ infer Γ r (some .bool) = some .bool then some .bool
    else none
  | .or l r, _ =>
    if infer Γ l (some .bool) = some .bool ∧ infer Γ r (some .bool) = some .bool then some .bool
    else none
  | .implies l r, _ =>
    if infer Γ l (some .bool) = some .bool ∧ infer Γ r (some .bool) = some .bool then some .bool
    else none
  | .remainder l r, _ =>
    if infer Γ l (some .int) = some .int ∧ infer Γ r (some .int) = some .int then some .int
    else none
  | .isInt e, _ => if infer Γ e (some .string) = some .string then some .bool else none
  | .toInt e, _ => if infer Γ e (some .string) = some .string then some .int else none
  | .isNone e, _ =>
    match infer Γ e none with
    | some (.option _) => some .bool
    | _ => none
  | .distinct _ e, _ =>
    match infer Γ e none with
    | some (.entityRef _) => some .bool
    | _ => none
  | .held e, exp =>
    match infer Γ e (exp.map .option) with
    | some (.option t) => some t
    | _ => none
  | .orElse false e f, exp =>
    match infer Γ e (exp.map .option) with
    | some (.option t) => if infer Γ f (some t) = some t then some t else none
    | _ => none
  | .orElse true e f, exp =>
    match infer Γ e exp with
    | some (.option t) =>
      if infer Γ f (some (.option t)) = some (.option t) then some (.option t) else none
    | _ => none
  | .inCase c i _ e, _ =>
    match env.cases c with
    | some cts =>
      match cts[i]? with
      | some t => if infer Γ e (some t) = some t then some (.choice c) else none
      | none => none
    | none => none
  | .isCase _ e, _ =>
    match infer Γ e none with
    | some (.choice _) => some .bool
    | _ => none
  | .caseOf i e, _ =>
    match infer Γ e none with
    | some (.choice c) =>
      match env.cases c with
      | some cts => cts[i]?
      | none => none
    | _ => none
  | .join parts, _ => (partsTy Γ parts).map fun _ => .string
  -- Only proof steps have these; a function never does (SPEC §7.45.9).
  -- A state test on an entity (the first case below) is the exception (SPEC §7.7).
  | .entityState of _, _ =>
    match infer Γ of none with
    | some (.entityRef _) => some .int
    | _ => none
  | .entity n fs ds, _ =>
    match env.entities n with
    | some ts => if tysOk Γ fs ts ∧ startsOk Γ ds (env.states n) then some (.entityRef n) else none
    | none => none
  | .entityWith of fs, _ =>
    match infer Γ of none with
    | some (.entityRef n) =>
      match env.entities n with
      | some ts => if fieldsOk Γ ts fs then some (.entityRef n) else none
      | none => none
    | _ => none
  | .entityMove of dim t fs, _ =>
    match infer Γ of none with
    | some (.entityRef n) =>
      match (env.states n)[dim]? with
      | some states =>
        match states[t]? with
        | some hts => if tysOk Γ fs hts then some (.entityRef n) else none
        | none => none
      | none => none
    | _ => none
  | .stateField of dim s i, _ =>
    match infer Γ of none with
    | some (.entityRef n) =>
      match (env.states n)[dim]? with
      | some states =>
        match states[s]? with
        | some hts => hts[i]?
        | none => none
      | none => none
    | _ => none
  | .listFind e _ key, _ =>
    match infer Γ e none, infer Γ key none with
    | some (.list _), some _ => some .int
    | _, _ => none
  | .listUpdate e position item, _ =>
    match infer Γ e none with
    | some (.list t) =>
      if infer Γ position (some .int) = some .int ∧
          infer { Γ with params := t :: Γ.params } item (some t) = some t then some (.list t)
      else none
    | _ => none
  | .listRemoveAt e position, _ =>
    match infer Γ e none with
    | some (.list t) => if infer Γ position (some .int) = some .int then some (.list t) else none
    | _ => none
  | .listMap s t e item, _ =>
    if infer Γ e (some (.list s)) = some (.list s) ∧
        infer { Γ with params := s :: Γ.params } item (some t) = some t then some (.list t)
    else none
  | .listAll e item, _ =>
    match infer Γ e none with
    | some (.list s) =>
      if infer { Γ with params := s :: Γ.params } item (some .bool) = some .bool then some .bool
      else none
    | _ => none
  | .once s e item, exp =>
    if infer Γ e (some s) = some s then infer { Γ with params := s :: Γ.params } item exp else none
  | .choose c thn els, exp =>
    match infer Γ thn exp with
    | some t =>
      if infer Γ c (some .bool) = some .bool ∧ infer Γ els (some t) = some t then some t else none
    | none => none

/-- The types of the parts of a text with expressions inside, each one word. -/
def partsTy (Γ : Ctx) : List Expr → Option (List Ty)
  | [] => some []
  | e :: es =>
    match infer Γ e none, partsTy Γ es with
    | some t, some ts =>
      if oneWord t then some (t :: ts) else none
    | _, _ => none

/-- The type every expression of a list has, said by the first that says it
alone; `exp` is the expected one, the answer for no expression. -/
def allTy (Γ : Ctx) : List Expr → Option Ty → Option Ty
  | [], exp => exp
  | e :: es, exp =>
    match infer Γ e exp with
    | some t =>
      match allTy Γ es (some t) with
      | some u => if u = t then some t else none
      | none => none
    | none =>
      match allTy Γ es exp with
      | some t => if infer Γ e (some t) = some t then some t else none
      | none => none

/-- The expressions have the types, one by one. -/
def tysOk (Γ : Ctx) : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, t :: ts => decide (infer Γ e (some t) = some t) && tysOk Γ es ts
  | _, _ => false

/-- Each change names a field of `ts` and has its type. -/
def fieldsOk (Γ : Ctx) (ts : List Ty) : List (Nat × Expr) → Bool
  | [] => true
  | (i, e) :: rest =>
    match ts[i]? with
    | some t => decide (infer Γ e (some t) = some t) && fieldsOk Γ ts rest
    | none => false

/-- A start state is one of `states`, with that state's fields, or a choice
between such. -/
def stateOk (Γ : Ctx) (states : List (List Ty)) : Expr → Bool
  | .inCase _ s _ (.record _ es) =>
    match states[s]? with
    | some hts => tysOk Γ es hts
    | none => false
  | .choose c thn els => decide (infer Γ c (some .bool) = some .bool) && stateOk Γ states thn && stateOk Γ states els
  | _ => false

/-- Each dimension starts in one of its states. -/
def startsOk (Γ : Ctx) : List Expr → List (List (List Ty)) → Bool
  | [], [] => true
  | e :: ds, states :: rest => stateOk Γ states e && startsOk Γ ds rest
  | _, _ => false
end
end

theorem picks_sound {ts : List Ty} : ∀ {is : List Nat} {sts : List Ty},
    picks ts is sts = true → Picks ts is sts
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [picks] at h
  | _ :: _, [], h => by simp [picks] at h
  | i :: is, t :: rest, h => by
    simp only [picks, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (picks_sound h.2)

section
variable {env : Env} {d : Nat → Bool}

/- `tysOk` and `startsOk` unfolded, said here: Lean gives a fixed number of steps to find
these itself, which the size of `infer` uses up. -/

theorem tysOk_none (Γ : Ctx) (t : Ty) (ts : List Ty) : tysOk env d Γ [] (t :: ts) = false := rfl

theorem tysOk_left (Γ : Ctx) (e : Expr) (es : List Expr) : tysOk env d Γ (e :: es) [] = false := rfl

theorem tysOk_cons (Γ : Ctx) (e : Expr) (es : List Expr) (t : Ty) (ts : List Ty) :
    tysOk env d Γ (e :: es) (t :: ts) =
      (decide (infer env d Γ e (some t) = some t) && tysOk env d Γ es ts) := rfl

theorem stateOk_state (Γ : Ctx) (states : List (List Ty)) (c n m : Name) (s : Nat) (es : List Expr) :
    stateOk env d Γ states (.inCase c s n (.record m es)) =
      match states[s]? with
      | some hts => tysOk env d Γ es hts
      | none => false := rfl

theorem stateOk_choose (Γ : Ctx) (states : List (List Ty)) (c thn els : Expr) :
    stateOk env d Γ states (.choose c thn els) =
      (decide (infer env d Γ c (some .bool) = some .bool) && stateOk env d Γ states thn &&
        stateOk env d Γ states els) := rfl

theorem startsOk_none (Γ : Ctx) (h : List (List Ty)) (hs : List (List (List Ty))) :
    startsOk env d Γ [] (h :: hs) = false := rfl

theorem startsOk_left (Γ : Ctx) (x : Expr) (xs : List Expr) :
    startsOk env d Γ (x :: xs) [] = false := rfl

theorem startsOk_cons (Γ : Ctx) (e : Expr) (ds : List Expr) (states : List (List Ty)) (rest : List (List (List Ty))) :
    startsOk env d Γ (e :: ds) (states :: rest) = (stateOk env d Γ states e && startsOk env d Γ ds rest) := rfl

mutual
/-- The checker follows the typing rules: a type it infers is one the
rules give, with `D` the slots `d` holds of. -/
theorem infer_sound : ∀ (e : Expr) (exp : Option Ty) (t : Ty),
    infer env d Γ e exp = some t → ExprTy env Γ (fun k => d k = true) e t
  | .bool _, _, t, h => by simp [infer] at h; subst h; exact .bool _
  | .int _, _, t, h => by simp [infer] at h; subst h; exact .int _
  | .text _, exp, t, h => by
    simp only [infer] at h
    split at h <;> cases h
    · exact .date _
    · exact .instant _
    · exact .text _
  | .dec _, _, t, h => by simp [infer] at h; subst h; exact .dec _
  | .none, exp, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .none _
    · cases h
  | .some e, exp, t, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact .some (infer_sound e _ u hu)
  | .list items, exp, t, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact .list (allTy_sound items _ u hu)
  | .record n fs, _, t, h => by
    simp only [infer] at h
    split at h
    · split at h
      · cases h; exact .record (by assumption) (tysOk_sound fs _ (by assumption))
      · cases h
    · cases h
  | .withFields base fs, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n hb
      split at h
      · rename_i ts hn
        split at h
        · cases h
          exact .withFields (infer_sound base none _ hb) hn (fieldsOk_sound ts fs (by assumption))
        · cases h
      · cases h
    · cases h
  | .shape of s indices, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      split at h
      · rename_i ts sts hn hs
        split at h
        · cases h
          exact .shape (infer_sound of none _ ho) hn hs (picks_sound (by assumption))
        · cases h
      · cases h
    · cases h
  | .field of i, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      split at h
      · rename_i ts hn
        exact .field (infer_sound of none _ ho) hn h
      · cases h
    · rename_i n ho
      split at h
      · rename_i ts hn
        exact .entityField (infer_sound of none _ ho) hn h
      · cases h
    · cases h
  | .param p, _, t, h => by simp only [infer] at h; exact .param h
  | .letVal k, _, t, h => by
    simp only [infer] at h
    split at h
    · exact .letVal (by assumption) h
    · cases h
  | .call f args, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i ps r hf
      split at h
      · cases h; exact .call hf (tysOk_sound args ps (by assumption))
      · cases h
    · cases h
  | .neg false e, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .negInt (infer_sound e _ _ he)
    · cases h
  | .neg true e, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .negDec (infer_sound e _ _ he)
    · cases h
  | .arith op false l r, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .arithInt (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .arith op true l r, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .arithDec (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .order op false l r, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .orderInt (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .order op true l r, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; exact .orderDec (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .textBefore i l r, _, t, h => by
    simp only [infer] at h; split at h
    · rename_i he; cases h; obtain ⟨rfl, hl, hr⟩ := he
      exact .textBefore (infer_sound l _ _ hl) (infer_sound r _ _ hr)
    · split at h
      · rename_i he; cases h; obtain ⟨rfl, hl, hr⟩ := he
        exact .dateBefore (infer_sound l _ _ hl) (infer_sound r _ _ hr)
      · split at h
        · rename_i he; cases h; obtain ⟨rfl, hl, hr⟩ := he
          exact .instantBefore (infer_sound l _ _ hl) (infer_sound r _ _ hr)
        · cases h
  | .equal l r, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i u hl
      split at h
      · cases h; exact .equal (infer_sound l _ _ hl) (infer_sound r _ _ (by assumption))
      · cases h
    · split at h
      · rename_i u hr
        split at h
        · cases h; exact .equal (infer_sound l _ _ (by assumption)) (infer_sound r _ _ hr)
        · cases h
      · cases h
  | .not e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .not (infer_sound e _ _ (by assumption))
    · cases h
  | .length e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .length (infer_sound e _ _ (by assumption))
    · cases h
  | .trim e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .trim (infer_sound e _ _ (by assumption))
    · cases h
  | .count e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .count (infer_sound e _ _ (by assumption))
    · cases h
  | .itemAt e p, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he
      split at h
      · rename_i hp
        cases h; exact .itemAt (infer_sound e _ _ he) (infer_sound p _ _ hp)
      · cases h
    · cases h
  | .append e i, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he
      split at h
      · rename_i hi
        cases h; exact .append (infer_sound e _ _ he) (infer_sound i _ _ hi)
      · cases h
    · cases h
    · split at h
      · rename_i hi
        split at h
        · rename_i he
          cases h; exact .append (infer_sound e _ _ he) (infer_sound i _ _ hi)
        · cases h
      · cases h
  | .and l r, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .and (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .or l r, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .or (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .implies l r, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .implies (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .remainder l r, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he; cases h; exact .remainder (infer_sound l _ _ he.1) (infer_sound r _ _ he.2)
    · cases h
  | .isInt e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .isInt (infer_sound e _ _ (by assumption))
    · cases h
  | .toInt e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .toInt (infer_sound e _ _ (by assumption))
    · cases h
  | .isNone e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .isNone (infer_sound e _ _ (by assumption))
    · cases h
  | .distinct _ e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .distinct (infer_sound e _ _ (by assumption))
    · cases h
  | .held e, exp, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .held (infer_sound e _ _ (by assumption))
    · cases h
  | .orElse false e f, exp, t, h => by
    simp only [infer] at h
    split at h
    · rename_i u hu
      split at h
      · cases h; exact .orElse (infer_sound e _ _ hu) (infer_sound f _ _ (by assumption))
      · cases h
    · cases h
  | .orElse true e f, exp, t, h => by
    simp only [infer] at h
    split at h
    · rename_i u hu
      split at h
      · cases h; exact .orElseKeep (infer_sound e _ _ hu) (infer_sound f _ _ (by assumption))
      · cases h
    · cases h
  | .inCase _ i n e, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i cts hcs
      split at h
      · rename_i u hu
        split at h
        · cases h; exact .inCase hcs hu (infer_sound e _ _ (by assumption))
        · cases h
      · cases h
    · cases h
  | .isCase i e, _, t, h => by
    simp only [infer] at h
    split at h
    · cases h; exact .isCase (infer_sound e _ _ (by assumption))
    · cases h
  | .caseOf i e, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i c he
      split at h
      · rename_i cts hcs
        exact .caseOf (infer_sound e _ _ he) hcs h
      · cases h
    · cases h
  | .join parts, _, t, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    obtain ⟨hs, hp⟩ := partsTy_sound parts ts hts
    exact .join hs hp
  | .entityState of d, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      cases h
      exact .entityState (infer_sound of none _ ho)
    · cases h
  | .entityWith of fs, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      split at h
      · rename_i ts hn
        split at h
        · rename_i hf
          cases h
          exact .entityWith (infer_sound of none _ ho) hn (fieldsOk_sound ts fs hf)
        · cases h
      · cases h
    · cases h
  | .entity n fs ds, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i ts hn
      split at h
      · rename_i hok
        cases h
        exact .entity hn (tysOk_sound fs ts hok.1) (startsOk_sound ds _ hok.2)
      · cases h
    · cases h
  | .entityMove of dim s fs, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      split at h
      · rename_i states hd
        split at h
        · rename_i hts hs
          split at h
          · rename_i hf
            cases h
            exact .entityMove (infer_sound of none _ ho) hd hs (tysOk_sound fs hts hf)
          · cases h
        · cases h
      · cases h
    · cases h
  | .stateField of dim s i, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i n ho
      split at h
      · rename_i states hd
        split at h
        · rename_i hts hs
          exact .stateField (infer_sound of none _ ho) hd hs h
        · cases h
      · cases h
    · cases h
  | .listFind e f key, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he hk
      cases h
      exact .listFind (infer_sound e none _ he) (infer_sound key none _ hk)
    · cases h
  | .listUpdate e position item, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i it he
      split at h
      · rename_i hb
        cases h
        exact .listUpdate (infer_sound e none _ he) (infer_sound position _ _ hb.1)
          (infer_sound item _ _ hb.2)
      · cases h
    · cases h
  | .listRemoveAt e position, _, t, h => by
    simp only [infer] at h
    split at h
    · rename_i it he
      split at h
      · rename_i hpos
        cases h
        exact .listRemoveAt (infer_sound e none _ he) (infer_sound position _ _ hpos)
      · cases h
    · cases h
  | .listMap s t e item, exp, _, h => by
    simp only [infer] at h
    split at h
    · rename_i hb
      cases h
      exact .listMap (infer_sound e _ _ hb.1) (infer_sound item _ _ hb.2)
    · cases h
  | .listAll e item, exp, _, h => by
    simp only [infer] at h
    split at h
    · rename_i s he
      split at h
      · rename_i hi
        cases h
        exact .listAll (infer_sound e _ _ he) (infer_sound item _ _ hi)
      · cases h
    · cases h
  | .once s e item, exp, t, h => by
    simp only [infer] at h
    split at h
    · rename_i he
      exact .once (infer_sound e _ _ he) (infer_sound item _ _ h)
    · cases h
  | .choose c thn els, exp, t, h => by
    simp only [infer] at h
    split at h
    · rename_i t' ht
      split at h
      · rename_i hb
        cases h
        exact .choose (infer_sound c _ _ hb.1) (infer_sound thn _ _ ht) (infer_sound els _ _ hb.2)
      · cases h
    · cases h

theorem partsTy_sound : ∀ (es : List Expr) (ts : List Ty),
    partsTy env d Γ es = some ts →
      ExprsTy env Γ (fun k => d k = true) es ts ∧ ∀ t ∈ ts, oneWord t = true
  | [], ts, h => by simp [partsTy] at h; subst h; exact ⟨.nil, by simp⟩
  | e :: es, ts, h => by
    simp only [partsTy] at h
    split at h
    · rename_i t us he hu
      split at h
      · rename_i hpt
        cases h
        obtain ⟨hs, hp⟩ := partsTy_sound es us hu
        refine ⟨.cons (infer_sound e _ _ he) hs, ?_⟩
        intro u hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hpt
        · exact hp u hm
      · cases h
    · cases h

theorem allTy_sound : ∀ (es : List Expr) (exp : Option Ty) (t : Ty),
    allTy env d Γ es exp = some t → ExprsAll env Γ (fun k => d k = true) es t
  | [], _, t, _ => .nil t
  | e :: es, exp, t, h => by
    simp only [allTy] at h
    split at h
    · rename_i t0 he
      split at h
      · rename_i u hu
        split at h
        · rename_i hut
          cases h; subst hut
          exact .cons (infer_sound e _ _ he) (allTy_sound es _ _ hu)
        · cases h
      · cases h
    · split at h
      · rename_i u hu
        split at h
        · rename_i he
          cases h; exact .cons (infer_sound e _ _ he) (allTy_sound es _ _ hu)
        · cases h
      · cases h

theorem tysOk_sound : ∀ (es : List Expr) (ts : List Ty),
    tysOk env d Γ es ts = true → ExprsTy env Γ (fun k => d k = true) es ts
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [tysOk_none] at h
  | _ :: _, [], h => by simp [tysOk_left] at h
  | e :: es, t :: ts, h => by
    simp only [tysOk_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons (infer_sound e _ _ h.1) (tysOk_sound es ts h.2)

theorem fieldsOk_sound : ∀ (ts : List Ty) (fs : List (Nat × Expr)),
    fieldsOk env d Γ ts fs = true → FieldsTy env Γ (fun k => d k = true) ts fs
  | _, [], _ => .nil
  | ts, (i, e) :: rest, h => by
    simp only [fieldsOk] at h
    split at h
    · rename_i t hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons hi (infer_sound e _ _ h.1) (fieldsOk_sound ts rest h.2)
    · cases h

theorem stateOk_sound : ∀ (states : List (List Ty)) (e : Expr),
    stateOk env d Γ states e = true → StateTy env Γ (fun k => d k = true) e states
  | states, .inCase _ _ _ (.record _ es), h => by
    rw [stateOk_state] at h
    split at h
    · rename_i hts hs
      exact .state hs (tysOk_sound es hts h)
    · cases h
  | states, .choose c thn els, h => by
    simp only [stateOk_choose, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .choose (infer_sound c _ _ h.1.1) (stateOk_sound states thn h.1.2) (stateOk_sound states els h.2)

theorem startsOk_sound : ∀ (ds : List Expr) (states : List (List (List Ty))),
    startsOk env d Γ ds states = true → StartsTy env Γ (fun k => d k = true) ds states
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [startsOk_none] at h
  | _ :: _, [], h => by simp [startsOk_left] at h
  | e :: ds, states :: rest, h => by
    simp only [startsOk_cons, Bool.and_eq_true] at h
    exact .cons (stateOk_sound states e h.1) (startsOk_sound ds rest h.2)
end
end

/-- `d` with slot `k` added. -/
def extB (d : Nat → Bool) (k : Nat) : Nat → Bool := fun j => d j || j == k

theorem ext_extB (d : Nat → Bool) (k : Nat) :
    (fun j => extB d k j = true) = ext (fun j => d j = true) k := by
  funext j
  simp [extB, ext]

/-- Whether a block returns on every path (`Returns`). -/
def returns : Block → Bool
  | .ret _ => true
  | .letS _ _ rest => returns rest
  | .check _ rest => returns rest
  | .ifS c thn els rest => (returns thn && (returns els || c matches .bool true)) || returns rest
  | .loop _ _ _ _ rest => returns rest
  | _ => false

theorem returns_sound : ∀ {b : Block}, returns b = true → Returns b
  | .ret _, _ => .ret _
  | .letS _ _ rest, h => .letS (returns_sound (b := rest) h)
  | .check _ rest, h => .check (returns_sound (b := rest) h)
  | .ifS _ thn els rest, h => by
    simp only [returns, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ht, he | hc⟩ | hr
    · exact .ifBoth (returns_sound ht) (returns_sound he)
    · rename_i c
      cases c with
      | bool b => cases b <;> simp at hc; exact .ifTrue (returns_sound ht)
      | _ => simp at hc
    · exact .ifRest (returns_sound hr)
  | .loop _ _ _ _ rest, h => .loop (returns_sound (b := rest) h)
  | .done, h => by simp [returns] at h
  | .write _ _, h => by simp [returns] at h
  | .ask _ _ _, h => by simp [returns] at h
  | .deferWrite _ _, h => by simp [returns] at h
  | .stop, h => by simp [returns] at h

/-- Whether a block of a function is well-typed (`BlockTy`). -/
def checkBlock (env : Env) (Γ : Ctx) (R : Ty) : (Nat → Bool) → Block → Bool
  | _, .done => true
  | d, .ret e => decide (infer env d Γ e (some R) = some R)
  | d, .letS k e rest =>
    match Γ.slots k with
    | some t => decide (infer env d Γ e (some t) = some t) && checkBlock env Γ R (extB d k) rest
    | none => false
  | d, .check cond rest =>
    decide (infer env d Γ cond (some .bool) = some .bool) && checkBlock env Γ R d rest
  | d, .ifS c thn els rest =>
    decide (infer env d Γ c (some .bool) = some .bool) && checkBlock env Γ R d thn &&
      checkBlock env Γ R d els && checkBlock env Γ R d rest
  | d, .loop k a b body rest =>
    decide (infer env d Γ a (some .int) = some .int) &&
      decide (infer env d Γ b (some .int) = some .int) && decide (Γ.slots k = some .int) &&
      checkBlock env Γ R (extB d k) body && checkBlock env Γ R d rest
  | _, _ => false

theorem checkBlock_sound {env : Env} {Γ : Ctx} {R : Ty} :
    ∀ {d : Nat → Bool} {b : Block}, checkBlock env Γ R d b = true →
      BlockTy env Γ R (fun k => d k = true) b
  | _, .done, _ => .done
  | d, .ret e, h => by
    simp only [checkBlock, decide_eq_true_eq] at h
    exact .ret (infer_sound e _ _ h)
  | d, .letS k e rest, h => by
    simp only [checkBlock] at h
    split at h
    · rename_i t hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hr := checkBlock_sound (d := extB d k) (b := rest) h.2
      rw [ext_extB] at hr
      exact .letS (infer_sound e _ _ h.1) hk hr
    · cases h
  | d, .check cond rest, h => by
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .check (infer_sound cond _ _ h.1) (checkBlock_sound h.2)
  | d, .ifS c thn els rest, h => by
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .ifS (infer_sound c _ _ h.1.1.1) (checkBlock_sound h.1.1.2) (checkBlock_sound h.1.2)
      (checkBlock_sound h.2)
  | d, .loop k a b body rest, h => by
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := checkBlock_sound (d := extB d k) (b := body) h.1.2
    rw [ext_extB] at hb
    exact .loop (infer_sound a _ _ h.1.1.1.1) (infer_sound b _ _ h.1.1.1.2) h.1.1.2 hb
      (checkBlock_sound h.2)
  | _, .write _ _, h => by simp [checkBlock] at h
  | _, .ask _ _ _, h => by simp [checkBlock] at h
  | _, .deferWrite _ _, h => by simp [checkBlock] at h
  | _, .stop, h => by simp [checkBlock] at h

/-- Whether a body is well-typed for its signature (`FnTy`): `letTypes` has
the types of its let slots. -/
def checkFunction (env : Env) (sig : List Ty × Ty) (letTypes : List Ty) (f : RFunction) : Bool :=
  checkBlock env ⟨sig.1, fun k => letTypes[k]?⟩ sig.2 (fun _ => false) f.body && returns f.body

theorem checkFunction_sound {env : Env} {sig : List Ty × Ty} {letTypes : List Ty}
    {f : RFunction} (h : checkFunction env sig letTypes f = true) : FnTy env sig f := by
  simp only [checkFunction, Bool.and_eq_true] at h
  have hb := checkBlock_sound h.1
  have : (fun k => (fun _ => false : Nat → Bool) k = true) = (fun _ => False) := by
    funext k; simp
  rw [this] at hb
  exact ⟨_, hb, returns_sound h.2⟩

/-- Whether a program is well-typed (`ProgramTy`): `letTypes` has the types
of the let slots of each function. -/
def checkProgram (env : Env) (fns : List RFunction) (letTypes : List (List Ty)) : Bool :=
  fns.length == env.sigs.length &&
    (List.range fns.length).all fun i =>
      match fns[i]?, env.sigs[i]? with
      | some f, some sig => checkFunction env sig (letTypes.getD i []) f
      | _, _ => false

/-- **The checker is sound**: a program it accepts is well-typed, so
`type_soundness` holds of it. -/
theorem checkProgram_sound {env : Env} {fns : List RFunction} {letTypes : List (List Ty)}
    (h : checkProgram env fns letTypes = true) : ProgramTy env fns := by
  simp only [checkProgram, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i f sig hf hs => ?_⟩
  have hi : i < fns.length := (List.getElem?_eq_some_iff.mp hf).1
  have := h.2 i hi
  rw [hf, hs] at this
  exact checkFunction_sound this

end Entia.Types
