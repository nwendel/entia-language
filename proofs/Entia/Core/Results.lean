import Entia.Core.Data

/-!
# What an operation gives is checked at the boundary (SPEC.md §7.37, R1)

A value an operation of an effect gives back to a command (`FileDb.get`
reading `db.json`, `FileDb.all`, ...) comes from outside the program: nothing
proved it. Before the command sees it, it is checked against every invariant
of its type, at every place inside it: the rules of a refinement, the
invariants of a value, of an entity and of an aggregate, and that no two
entities of one type in an aggregate share an identity. When one or more do
not hold, the command fails with `BrokenInvariant`, listing every broken one
with the place it was found (SPEC §7.37.2).

The rule is one for every operation and every type: what is checked follows
from the type the operation gives, never from the effect or the operation's
name. A type as the check reads it (`CTy`) keeps its refinements, which the
run form's types do not have; what each declared type has inside and which
rules it has is a table of the program (`Guards`). The reference executor runs
this check.

What is proved:

- `mem_check`: an entry is in the list exactly when it is an identity that is
  there twice, or names a place of the value where everything inside is sound,
  and one of that place's rules that is false there: a rule is proved to have a
  meaning for such values only, so it is worked out for no other;
- `check_nil`: the list is empty, and the command goes on, exactly when every
  rule holds at every place and no identity is there twice;
- `checkAt_eq`: what is inside a value is checked before its own rules, in the
  order the type gives them (a refinement's base before its own rules);
- `check_order`: with the rules of every type in another order, the same are
  listed, so none counts on another one (SPEC §7.19.9).

TRUSTED DEFINITIONS: `Rule`, `CTy`, `Guard`, `Guards`, `Where`, `Step`,
`parts`, `enter`, `own`, `ownedIn`, `repeats`, `Entry`, `twice`, `Spot.holds`,
`Spot.check`, `gather`, `checkAt`, `check`, `Place`, `Sound`, `Reordered`. They are §7.37.1 and §7.37.2; review them like
spec text. That `crates/entia_codegen` builds the same check is tested by the
conformance cases, which run on both.
-/

namespace Entia.Results
open Entia.Core Entia.Run

/-- A rule of a type: its name, and what must be true of the value: of its
fields (`Param k` is field `k`) for a value, of itself (`Param 0`) for any
other. -/
structure Rule where
  name : String
  expr : Expr
  deriving Repr, Inhabited

/-- A type with the refinements in it. -/
inductive CTy where
  /-- A built-in type: nothing to check. -/
  | leaf
  | refined (name : Name) (base : CTy)
  | option (of : CTy)
  | list (of : CTy)
  /-- A value, a choice, an entity or an aggregate, by its name. -/
  | named (name : Name)
  deriving Repr, Inhabited

/-- What the check reads of a declared type. -/
structure Guard where
  name : Name := ""
  /-- The types of its fields; of a choice, of its cases. -/
  fields : List CTy := []
  /-- The types of the fields of each state, per dimension. -/
  states : List (List (List CTy)) := []
  rules : List Rule := []
  deriving Repr, Inhabited

/-- Every declared type of a program, refinements among them. -/
abbrev Guards := List Guard

def Guards.get (G : Guards) (n : Name) : Guard := (G.find? (·.name == n)).getD {}

/-- Where the check is: in the aggregate with this identity, if in any, at this
place inside it. -/
structure Where where
  identity : Option String := none
  path : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- One step further inside: `lines`, `status.reason`, `[2]`, `[L1]`. -/
inductive Step where
  | same
  | field (name : String)
  | element (label : String)

def Step.on : Step → Where → Where
  | .same, w => w
  | .field name, w => { w with path := if w.path == "" then name else w.path ++ "." ++ name }
  | .element label, w => { w with path := w.path ++ "[" ++ label ++ "]" }

/-- An identity as a report names it: a text as it is, any other as JSON. -/
def identityText (K : Kinds) (v : Value) : String :=
  match write K v with
  | .text s => s
  | d => d.compact

/-- The identity of an entity or an aggregate. -/
def identityOf (K : Kinds) (v : Value) : Value :=
  v.toEnt.fields.getD (K.shape v.toEnt.name).key .none

/-- The step to an element of a list: an entity is named by its identity, any
other by its position; an aggregate is a place of its own (`enter`). -/
def elementStep (K : Kinds) (i : Nat) : Value → Step
  | v@(.entity n ..) =>
    if (K.shape n).aggregate then .same else .element (identityText K (identityOf K v))
  | _ => .element (toString i)

/-- What is directly inside a value of a type, in order: the step to it, its
type and the value. -/
def parts (G : Guards) (K : Kinds) : CTy → Value → List (Step × CTy × Value)
  | .refined _ base, v => [(.same, base, v)]
  | .option t, .some v => [(.same, t, v)]
  | .list t, .list vs => vs.zipIdx.map fun (v, i) => (elementStep K i v, t, v)
  | .named n, .record _ vs =>
    (((K.value n).fields.zip (G.get n).fields).zip vs).map fun ((f, t), v) => (.field f.name, t, v)
  | .named n, .case _ i v => ((G.get n).fields[i]?).toList.map fun t => (.same, t, v)
  | .named n, .entity _ vs ds _ =>
    (((K.shape n).fields.zip (G.get n).fields).zip vs).map
        (fun ((f, t), v) => (.field f.name, t, v)) ++
      (((K.shape n).dims.zip (G.get n).states).zip ds).flatMap fun ((d, types), (s, vs)) =>
        (((d.states.getD s { name := "" }).fields.zip (types.getD s [])).zip vs).map
          fun ((f, t), v) => (.field (d.name ++ "." ++ f.name), t, v)
  | _, _ => []

/-- Into a value of a type: an aggregate is where the places inside it are
named from. -/
def enter (K : Kinds) : CTy → Value → Where → Where
  | .named n, v, w =>
    if (K.shape n).aggregate then { w with identity := some (identityText K (identityOf K v)) } else w
  | _, _, w => w

/-- A rule at a place: where, the type whose rule it is, its name, and what
must be true of what. -/
structure Spot where
  «at» : Where
  type : Name
  invariant : String
  args : List Value
  expr : Expr

theorem size_items {v : Value} {t : Value} (h : t ∈ v.items) : sizeOf t < sizeOf v := by
  cases v <;> simp only [Value.items, List.not_mem_nil] at h
  have := List.sizeOf_lt_of_mem h
  simp; omega

theorem size_field {v : Value} {i : Nat} : sizeOf (v.toEnt.fields.getD i .none) < sizeOf v ∨
    v.toEnt.fields.getD i .none = .none := by
  rw [List.getD_eq_getElem?_getD]
  cases h : v.toEnt.fields[i]? with
  | none => exact .inr rfl
  | some w =>
    left
    cases v <;> simp only [Value.toEnt, List.getElem?_nil, reduceCtorEq] at h
    have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
    simp; omega

/-- Every entity that is owned in an entity or an aggregate, at any depth, each
before those it owns: its type, its identity and where it is. -/
def ownedIn (K : Kinds) (v : Value) (w : Where) : List (Name × Value × Where) :=
  (K.shape v.toEnt.name).fields.zipIdx.flatMap fun (f, i) =>
    match f.ty with
    | .list (.entityRef n) =>
      (v.toEnt.fields.getD i .none).items.attach.flatMap fun ⟨e, _⟩ =>
        let w := (Step.element (identityText K (identityOf K e))).on ((Step.field f.name).on w)
        (n, identityOf K e, w) :: ownedIn K e w
    | _ => []
termination_by sizeOf v
decreasing_by
  rename_i he
  have h1 := size_items he
  rcases @size_field v i with h | h
  · omega
  · rw [h] at he; simp [Value.items] at he

/-- The entities whose identity one of their type before them has (SPEC
§7.14.1). -/
def repeats : List (Name × Value) → List (Name × Value × Where) → List (Name × Where)
  | _, [] => []
  | seen, (n, key, w) :: rest =>
    (if seen.any fun (m, k) => m == n && k.eq key then [(n, w)] else []) ++
      repeats ((n, key) :: seen) rest

/-- The rules a value of a type has itself, in order. -/
def own (G : Guards) : CTy → Value → Where → List Spot
  | .refined n _, v, w => (G.get n).rules.map fun r => ⟨w, n, r.name, [v], r.expr⟩
  | .named n, .record _ vs, w => (G.get n).rules.map fun r => ⟨w, n, r.name, vs, r.expr⟩
  | .named n, v@(.entity ..), w => (G.get n).rules.map fun r => ⟨w, n, r.name, [v], r.expr⟩
  | _, _, _ => []

theorem zip_right {α β : Type} {as : List α} {bs : List β} {a : α} {b : β}
    (h : (a, b) ∈ as.zip bs) : b ∈ bs := (List.of_mem_zip h).2

/-- What is inside a value is smaller, or the same value at a smaller type. -/
theorem parts_size {G : Guards} {K : Kinds} {t t' : CTy} {v v' : Value} {s : Step}
    (h : (s, t', v') ∈ parts G K t v) :
    sizeOf v' < sizeOf v ∨ (sizeOf v' = sizeOf v ∧ sizeOf t' < sizeOf t) := by
  unfold parts at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    right; simp; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    left; simp
  · simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨w, i, hm, _, _, rfl⟩ := h
    have := List.sizeOf_lt_of_mem (List.fst_mem_of_mem_zipIdx hm)
    simp only at this
    left; simp; omega
  · simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨_, _, w, hm, _, _, rfl⟩ := h
    have := List.sizeOf_lt_of_mem (zip_right hm)
    left; simp; omega
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    left; simp; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq, Prod.exists] at h
    rcases h with ⟨_, _, w, hm, _, _, rfl⟩ | ⟨_, _, s, vs, hd, _, _, w, hm, _, _, rfl⟩
    · have := List.sizeOf_lt_of_mem (zip_right hm)
      left; simp; omega
    · have h1 := List.sizeOf_lt_of_mem (zip_right hm)
      have h2 := List.sizeOf_lt_of_mem (zip_right hd)
      simp at h2
      left; simp; omega
  · simp at h

/-- One broken invariant: where it was found, the type whose rule it is, and
the rule's name (SPEC §7.37.2). -/
structure Entry where
  «at» : Where
  type : Name
  invariant : String
  deriving DecidableEq, Repr

def Spot.entry (s : Spot) : Entry := ⟨s.at, s.type, s.invariant⟩

/-- The identities that an aggregate has twice: each breaks `uniqueIdentity`. -/
def twice (K : Kinds) : CTy → Value → Where → List Entry
  | .named n, v@(.entity ..), w =>
    if (K.shape n).aggregate then
      (repeats [] (ownedIn K v w)).map fun (m, w) => ⟨w, m, "uniqueIdentity"⟩
    else []
  | _, _, _ => []

/-- Whether the rule holds there. One that cannot be worked out (`Overflow`,
`TooDeep`) fails the command as it is. -/
def Spot.holds (call : Nat → List Value → Except Failure Value) (s : Spot) :
    Except Failure Bool := do
  match ← eval call s.args [] s.expr with
  | .bool b => return b
  | _ => throw stuck

/-- What is listed of a rule: nothing when it holds. -/
def Spot.check (call : Nat → List Value → Except Failure Value) (s : Spot) :
    Except Failure (List Entry) := do
  return if ← s.holds call then [] else [s.entry]

/-- What is listed of each, in order. -/
def gather {α : Type} (f : α → Except Failure (List Entry)) : List α → Except Failure (List Entry)
  | [] => .ok []
  | a :: rest => do
    let first ← f a
    let later ← gather f rest
    return first ++ later

/-- What a value of a type breaks, at `w`: what is inside comes first, then the
identities, and its own rules are asked only when all of that is sound (SPEC
§7.37.1). -/
def checkAt (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (t : CTy)
    (v : Value) (w : Where) : Except Failure (List Entry) := do
  let inside ← gather (fun ⟨(s, t', v'), _⟩ => checkAt G K call t' v' (s.on (enter K t v w)))
    (parts G K t v).attach
  match inside ++ twice K t v (enter K t v w) with
  | [] => gather (·.check call) (own G t v (enter K t v w))
  | broken => return broken
termination_by (sizeOf v, sizeOf t)
decreasing_by
  rename_i h
  rcases parts_size h with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

/-- What a value of a type breaks: nothing, and the command goes on, or every
broken invariant (SPEC §7.37.2). -/
def check (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (t : CTy)
    (v : Value) : Except Failure (List Entry) :=
  checkAt G K call t v {}

/-! ## What is proved -/

/-- `Place t v w u x y`: inside the value `v` of type `t`, at `w`, there is the
value `x` of type `u`, at `y`. -/
inductive Place (G : Guards) (K : Kinds) : CTy → Value → Where → CTy → Value → Where → Prop where
  | here (t : CTy) (v : Value) (w : Where) : Place G K t v w t v (enter K t v w)
  | inside {t t' u : CTy} {v v' x : Value} {w y : Where} {s : Step} :
      (s, t', v') ∈ parts G K t v → Place G K t' v' (s.on (enter K t v w)) u x y →
      Place G K t v w u x y

/-- Everything inside the value `x` of type `u` at `y` keeps its rules, and no
identity is there twice. -/
def Sound (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (u : CTy)
    (x : Value) (y : Where) : Prop :=
  (∀ p ∈ parts G K u x, checkAt G K call p.2.1 p.2.2 (p.1.on y) = .ok []) ∧ twice K u x y = []

theorem gather_attach {α : Type} (f : α → Except Failure (List Entry)) (l : List α) :
    gather (fun a : { a // a ∈ l } => f a.1) l.attach = gather f l := by
  have map : ∀ {β : Type} (g : β → α) (bs : List β),
      gather (fun b => f (g b)) bs = gather f (bs.map g) := by
    intro β g bs
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [gather, List.map_cons, ih]
  rw [map Subtype.val, List.attach_map_subtype_val]

/-- **Order** (SPEC §7.37.1): what is inside a value, in order, and then, when
that is sound, the value's own rules. -/
theorem checkAt_eq (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value)
    (t : CTy) (v : Value) (w : Where) :
    checkAt G K call t v w = (do
      let inside ← gather (fun p => checkAt G K call p.2.1 p.2.2 (p.1.on (enter K t v w)))
        (parts G K t v)
      match inside ++ twice K t v (enter K t v w) with
      | [] => gather (·.check call) (own G t v (enter K t v w))
      | broken => return broken) := by
  rw [checkAt, ← gather_attach (l := parts G K t v), ← gather_attach (l := (parts G K t v).attach)]

theorem gather_cons {α : Type} {f : α → Except Failure (List Entry)} {a : α} {l : List α}
    {es : List Entry} : gather f (a :: l) = .ok es ↔
      ∃ xs ys, f a = .ok xs ∧ gather f l = .ok ys ∧ es = xs ++ ys := by
  simp only [gather, bind, Except.bind, pure, Except.pure]
  cases f a <;> cases gather f l <;> simp [eq_comm]

theorem mem_gather {α : Type} {f : α → Except Failure (List Entry)} :
    ∀ {l : List α} {es : List Entry}, gather f l = .ok es →
      (∀ e, e ∈ es ↔ ∃ a ∈ l, ∃ xs, f a = .ok xs ∧ e ∈ xs) ∧ ∀ a ∈ l, ∃ xs, f a = .ok xs
  | [], es, h => by cases h; simp
  | a :: l, es, h => by
    obtain ⟨xs, ys, hx, hy, rfl⟩ := gather_cons.1 h
    obtain ⟨ih, all⟩ := mem_gather hy
    refine ⟨fun e => ?_, fun b hb => ?_⟩
    · simp [ih, hx]
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨xs, hx⟩
      · exact all b hb

theorem gather_nil {α : Type} {f : α → Except Failure (List Entry)} :
    ∀ {l : List α}, gather f l = .ok [] ↔ ∀ a ∈ l, f a = .ok []
  | [] => by simp [gather]
  | a :: l => by
    rw [gather_cons]
    constructor
    · rintro ⟨xs, ys, hx, hy, h⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
      exact List.forall_mem_cons.2 ⟨hx, gather_nil.1 hy⟩
    · intro h
      exact ⟨[], [], h a List.mem_cons_self,
        gather_nil.2 fun b hb => h b (List.mem_cons_of_mem _ hb), rfl⟩

theorem spot_check {call : Nat → List Value → Except Failure Value} {s : Spot} {es : List Entry} :
    s.check call = .ok es ↔ ∃ b, s.holds call = .ok b ∧ es = if b then [] else [s.entry] := by
  simp only [Spot.check, bind, Except.bind, pure, Except.pure]
  cases s.holds call <;> simp [eq_comm]

/-- What was listed: what is inside and the identities, or, when nothing of
that was, the own rules. -/
theorem checkAt_ok {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} {w : Where} {es : List Entry} : checkAt G K call t v w = .ok es ↔
      (Sound G K call t v (enter K t v w) ∧
        gather (·.check call) (own G t v (enter K t v w)) = .ok es) ∨
      (es ≠ [] ∧ ∃ xs, gather (fun p => checkAt G K call p.2.1 p.2.2 (p.1.on (enter K t v w)))
        (parts G K t v) = .ok xs ∧ es = xs ++ twice K t v (enter K t v w)) := by
  rw [checkAt_eq, Sound, ← gather_nil]
  simp only [bind, Except.bind, pure, Except.pure]
  cases gather (fun p => checkAt G K call p.2.1 p.2.2 (p.1.on (enter K t v w))) (parts G K t v) with
  | error => simp
  | ok inside =>
    simp only [Except.ok.injEq, exists_eq_left', ← List.append_eq_nil_iff]
    cases inside ++ twice K t v (enter K t v w) with
    | nil =>
      simp only [true_and]
      constructor
      · exact .inl
      · rintro (h | ⟨h, rfl⟩)
        · exact h
        · exact absurd rfl h
    | cons a l =>
      simp only [reduceCtorEq, false_and, false_or, Except.ok.injEq]
      constructor
      · rintro rfl; exact ⟨by simp, rfl⟩
      · rintro ⟨_, rfl⟩; rfl

theorem place_cases {G : Guards} {K : Kinds} {t u : CTy} {v x : Value} {w y : Where}
    (h : Place G K t v w u x y) : (u = t ∧ x = v ∧ y = enter K t v w) ∨
      ∃ p ∈ parts G K t v, Place G K p.2.1 p.2.2 (p.1.on (enter K t v w)) u x y := by
  cases h with
  | here => exact .inl ⟨rfl, rfl, rfl⟩
  | inside hp hpl => exact .inr ⟨_, hp, hpl⟩

/-- What a place of the value adds to the list: an identity that is there twice,
or, where everything inside is sound, a rule that is false. -/
def Breaks (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (u : CTy)
    (x : Value) (y : Where) (e : Entry) : Prop :=
  e ∈ twice K u x y ∨
    Sound G K call u x y ∧ ∃ s ∈ own G u x y, s.holds call = .ok false ∧ e = s.entry

theorem mem_checkAt {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} {w : Where} {es : List Entry} (h : checkAt G K call t v w = .ok es)
    (e : Entry) : e ∈ es ↔ ∃ u x y, Place G K t v w u x y ∧ Breaks G K call u x y e := by
  rcases checkAt_ok.1 h with ⟨sound, hg⟩ | ⟨some, xs, hg, rfl⟩
  · have mine : e ∈ es ↔
        ∃ s ∈ own G t v (enter K t v w), s.holds call = .ok false ∧ e = s.entry := by
      rw [(mem_gather hg).1 e]
      constructor
      · rintro ⟨s, hs, xs, hx, he⟩
        obtain ⟨b, hb, rfl⟩ := spot_check.1 hx
        cases b with
        | true => simp at he
        | false => exact ⟨s, hs, hb, by simpa using he⟩
      · rintro ⟨s, hs, hf, rfl⟩
        exact ⟨s, hs, _, spot_check.2 ⟨false, hf, rfl⟩, by simp⟩
    rw [mine]
    constructor
    · intro hs
      exact ⟨t, v, _, .here t v w, .inr ⟨sound, hs⟩⟩
    · rintro ⟨u, x, y, hp, hb⟩
      rcases place_cases hp with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, hpl⟩
      · rcases hb with hb | hb
        · rw [sound.2] at hb; simp at hb
        · exact hb.2
      · have := (mem_checkAt (sound.1 p hp) e).2 ⟨u, x, y, hpl, hb⟩
        simp at this
  · rw [List.mem_append]
    constructor
    · rintro (he | he)
      · obtain ⟨p, hp, xs, hx, he⟩ := ((mem_gather hg).1 e).1 he
        obtain ⟨u, x, y, hpl, hb⟩ := (mem_checkAt hx e).1 he
        exact ⟨u, x, y, .inside hp hpl, hb⟩
      · exact ⟨t, v, _, .here t v w, .inl he⟩
    · rintro ⟨u, x, y, hp, hb⟩
      rcases place_cases hp with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, hpl⟩
      · rcases hb with hb | ⟨sound, _⟩
        · exact .inr hb
        · rw [gather_nil.2 sound.1, Except.ok.injEq] at hg
          exact absurd (by rw [← hg, sound.2]; rfl) some
      · obtain ⟨xs, hx⟩ := (mem_gather hg).2 p hp
        exact .inl (((mem_gather hg).1 e).2
          ⟨p, hp, xs, hx, (mem_checkAt hx e).2 ⟨u, x, y, hpl, hb⟩⟩)
termination_by (sizeOf v, sizeOf t)
decreasing_by
  all_goals
    rcases parts_size hp with h | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h
    · rw [h1]; exact Prod.Lex.right _ h2

/-- **The list has every broken invariant that has a meaning and nothing else**
(SPEC §7.37.2): an entry is in it exactly when at some place of the value it is
an identity that is there twice, or, with nothing broken inside, a rule of the
type that is false. -/
theorem mem_check {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} {es : List Entry} (h : check G K call t v = .ok es) (e : Entry) :
    e ∈ es ↔ ∃ u x y, Place G K t v {} u x y ∧ Breaks G K call u x y e :=
  mem_checkAt h e

theorem checkAt_nil {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} {w : Where} : checkAt G K call t v w = .ok [] ↔
      ∀ u x y, Place G K t v w u x y →
        twice K u x y = [] ∧ ∀ s ∈ own G u x y, s.holds call = .ok true := by
  have mine : gather (·.check call) (own G t v (enter K t v w)) = .ok [] ↔
      ∀ s ∈ own G t v (enter K t v w), s.holds call = .ok true := by
    rw [gather_nil]
    refine forall₂_congr fun s _ => ?_
    rw [spot_check]
    constructor
    · rintro ⟨b, hb, h⟩; cases b <;> simp_all
    · intro h; exact ⟨true, h, rfl⟩
  constructor
  · intro h u x y hp
    rcases checkAt_ok.1 h with ⟨sound, hg⟩ | ⟨some, _⟩
    · rcases place_cases hp with ⟨rfl, rfl, rfl⟩ | ⟨p, hp, hpl⟩
      · exact ⟨sound.2, mine.1 hg⟩
      · exact checkAt_nil.1 (sound.1 p hp) u x y hpl
    · exact absurd rfl some
  · intro h
    have here := h _ _ _ (.here t v w)
    exact checkAt_ok.2 (.inl ⟨⟨fun p hp => checkAt_nil.2 fun u x y hpl => h u x y (.inside hp hpl),
      here.1⟩, mine.2 here.2⟩)
termination_by (sizeOf v, sizeOf t)
decreasing_by
  all_goals
    rcases parts_size hp with h | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h
    · rw [h1]; exact Prod.Lex.right _ h2

/-- **The command goes on exactly when everything holds**: nothing is listed
exactly when no identity is there twice and every rule holds at every place of
the value. -/
theorem check_nil {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} : check G K call t v = .ok [] ↔
      ∀ u x y, Place G K t v {} u x y →
        twice K u x y = [] ∧ ∀ s ∈ own G u x y, s.holds call = .ok true :=
  checkAt_nil

/-- The same types, with the rules of each in some other order. -/
def Reordered (G G' : Guards) : Prop :=
  ∀ n, (G'.get n).fields = (G.get n).fields ∧ (G'.get n).states = (G.get n).states ∧
    (G.get n).rules.Perm (G'.get n).rules

theorem parts_order {G G' : Guards} (h : Reordered G G') (K : Kinds) (t : CTy) (v : Value) :
    parts G' K t v = parts G K t v := by
  unfold parts
  split <;> simp only [(h _).1, (h _).2.1]

theorem own_order {G G' : Guards} (h : Reordered G G') (t : CTy) (v : Value)
    (w : Where) : (own G t v w).Perm (own G' t v w) := by
  unfold own
  split
  · exact (h _).2.2.map _
  · exact (h _).2.2.map _
  · exact (h _).2.2.map _
  · exact .refl _

theorem gather_order {α : Type} {f g : α → Except Failure (List Entry)} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ es, f a = .ok es → ∃ es', g a = .ok es' ∧ es.Perm es') →
      ∀ {es}, gather f l = .ok es → ∃ es', gather g l = .ok es' ∧ es.Perm es'
  | [], _, es, h => ⟨es, h, .refl _⟩
  | a :: l, hfg, es, h => by
    obtain ⟨xs, ys, hx, hy, rfl⟩ := gather_cons.1 h
    obtain ⟨xs', hx', px⟩ := hfg a List.mem_cons_self xs hx
    obtain ⟨ys', hy', py⟩ := gather_order (fun b hb => hfg b (List.mem_cons_of_mem _ hb)) hy
    exact ⟨_, gather_cons.2 ⟨_, _, hx', hy', rfl⟩, px.append py⟩

theorem gather_perm {α : Type} {f : α → Except Failure (List Entry)} {l l' : List α}
    (h : l.Perm l') : ∀ {es}, gather f l = .ok es → ∃ es', gather f l' = .ok es' ∧ es.Perm es' := by
  induction h with
  | nil => intro es h; exact ⟨es, h, .refl _⟩
  | cons a _ ih =>
    intro es h
    obtain ⟨xs, ys, hx, hy, rfl⟩ := gather_cons.1 h
    obtain ⟨ys', hy', p⟩ := ih hy
    exact ⟨_, gather_cons.2 ⟨_, _, hx, hy', rfl⟩, p.append_left _⟩
  | swap a b l =>
    intro es h
    obtain ⟨xs, _, hx, h2, rfl⟩ := gather_cons.1 h
    obtain ⟨ys, zs, hy, hz, rfl⟩ := gather_cons.1 h2
    refine ⟨_, gather_cons.2 ⟨_, _, hy, gather_cons.2 ⟨_, _, hx, hz, rfl⟩, rfl⟩, ?_⟩
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih ih' =>
    intro es h
    obtain ⟨_, h', p⟩ := ih h
    obtain ⟨es', h'', p'⟩ := ih' h'
    exact ⟨es', h'', p.trans p'⟩

theorem checkAt_order {G G' : Guards} (h : Reordered G G') {K : Kinds}
    {call : Nat → List Value → Except Failure Value} {t : CTy} {v : Value} {w : Where}
    {es : List Entry} (hc : checkAt G K call t v w = .ok es) :
    ∃ es', checkAt G' K call t v w = .ok es' ∧ es.Perm es' := by
  have inner : ∀ {fs}, gather (fun p => checkAt G K call p.2.1 p.2.2 (p.1.on (enter K t v w)))
        (parts G K t v) = .ok fs →
      ∃ fs', gather (fun p => checkAt G' K call p.2.1 p.2.2 (p.1.on (enter K t v w)))
        (parts G' K t v) = .ok fs' ∧ fs.Perm fs' := by
    rw [parts_order h]
    exact gather_order fun p hp es he => checkAt_order h he
  rcases checkAt_ok.1 hc with ⟨sound, hg⟩ | ⟨some, xs, hg, rfl⟩
  · obtain ⟨fs, hf, p⟩ := inner (gather_nil.2 sound.1)
    rw [List.nil_perm.1 p] at hf
    obtain ⟨es', he, p⟩ := gather_perm (own_order h t v _) hg
    exact ⟨es', checkAt_ok.2 (.inl ⟨⟨gather_nil.1 hf, sound.2⟩, he⟩), p⟩
  · obtain ⟨xs', he, p⟩ := inner hg
    have p := p.append_right (twice K t v (enter K t v w))
    exact ⟨_, checkAt_ok.2 (.inr ⟨fun h => some (List.perm_nil.1 (h ▸ p)), xs', he, rfl⟩), p⟩
termination_by (sizeOf v, sizeOf t)
decreasing_by
  rcases parts_size (s := p.1) (t' := p.2.1) (v' := p.2.2) hp with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

/-- **The order of the rules never matters** (SPEC §7.19.9): with the rules of
every type in another order, the same are broken, and where one could not be
worked out, one cannot. -/
theorem check_order {G G' : Guards} (h : Reordered G G') {K : Kinds}
    {call : Nat → List Value → Except Failure Value} {t : CTy} {v : Value} {es : List Entry}
    (hc : check G K call t v = .ok es) : ∃ es', check G' K call t v = .ok es' ∧ es.Perm es' :=
  checkAt_order h hc

end Entia.Results
