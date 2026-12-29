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

- `mem_spots`: what is checked is every rule of the type at every place of the
  value, and nothing else;
- `mem_check`: an entry is in the list exactly when it names a place of the
  value and one of that place's rules that is false there;
- `check_nil`: the list is empty, and the command goes on, exactly when every
  rule holds at every place;
- `spots_order`: what is inside a value is listed before its own rules, in the
  order the type gives them (a refinement's base before its own rules);
- `check_order`: with the rules of every type in another order, the same are
  listed, so none counts on another one (SPEC §7.19.9).

TRUSTED DEFINITIONS: `Rule`, `CTy`, `Guard`, `Guards`, `Where`, `Step`,
`parts`, `enter`, `own`, `ownedIn`, `repeats`, `spots`, `Entry`, `Spot.holds`,
`broken`, `check`, `Place`, `Reordered`. They are §7.37.1 and §7.37.2; review them like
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

/-- The rules a value of a type has itself, in order. A repeated identity
breaks `uniqueIdentity`, whatever else is true. -/
def own (G : Guards) (K : Kinds) : CTy → Value → Where → List Spot
  | .refined n _, v, w => (G.get n).rules.map fun r => ⟨w, n, r.name, [v], r.expr⟩
  | .named n, .record _ vs, w => (G.get n).rules.map fun r => ⟨w, n, r.name, vs, r.expr⟩
  | .named n, v@(.entity ..), w =>
    (if (K.shape n).aggregate then
        (repeats [] (ownedIn K v w)).map fun (m, w) => ⟨w, m, "uniqueIdentity", [], .bool false⟩
      else []) ++
      (G.get n).rules.map fun r => ⟨w, n, r.name, [v], r.expr⟩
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

/-- Every rule at every place of a value of a type: what is inside comes
first, then its own rules (SPEC §7.37.1). -/
def spots (G : Guards) (K : Kinds) (t : CTy) (v : Value) (w : Where) : List Spot :=
  ((parts G K t v).attach.flatMap fun ⟨(s, t', v'), _⟩ => spots G K t' v' (s.on (enter K t v w))) ++
    own G K t v (enter K t v w)
termination_by (sizeOf v, sizeOf t)
decreasing_by
  rename_i h
  rcases parts_size h with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

/-- One broken invariant: where it was found, the type whose rule it is, and
the rule's name (SPEC §7.37.2). -/
structure Entry where
  «at» : Where
  type : Name
  invariant : String
  deriving DecidableEq, Repr

def Spot.entry (s : Spot) : Entry := ⟨s.at, s.type, s.invariant⟩

/-- Whether the rule holds there. One that cannot be worked out (`Overflow`,
`TooDeep`) fails the command as it is. -/
def Spot.holds (call : Nat → List Value → Except Failure Value) (s : Spot) :
    Except Failure Bool := do
  match ← eval call s.args [] s.expr with
  | .bool b => return b
  | _ => throw stuck

/-- The broken ones, in order. -/
def broken (call : Nat → List Value → Except Failure Value) :
    List Spot → Except Failure (List Entry)
  | [] => .ok []
  | s :: rest => do
    let holds ← s.holds call
    let later ← broken call rest
    return if holds then later else s.entry :: later

/-- What a value of a type breaks: nothing, and the command goes on, or every
broken invariant (SPEC §7.37.2). -/
def check (G : Guards) (K : Kinds) (call : Nat → List Value → Except Failure Value) (t : CTy)
    (v : Value) : Except Failure (List Entry) :=
  broken call (spots G K t v {})

/-! ## What is proved -/

/-- `Place t v w u x y`: inside the value `v` of type `t`, at `w`, there is the
value `x` of type `u`, at `y`. -/
inductive Place (G : Guards) (K : Kinds) : CTy → Value → Where → CTy → Value → Where → Prop where
  | here (t : CTy) (v : Value) (w : Where) : Place G K t v w t v (enter K t v w)
  | inside {t t' u : CTy} {v v' x : Value} {w y : Where} {s : Step} :
      (s, t', v') ∈ parts G K t v → Place G K t' v' (s.on (enter K t v w)) u x y →
      Place G K t v w u x y

/-- **Order** (SPEC §7.37.1): what is inside a value, in order, and then the
value's own rules. -/
theorem spots_order (G : Guards) (K : Kinds) (t : CTy) (v : Value) (w : Where) :
    spots G K t v w = (parts G K t v).flatMap (fun p => spots G K p.2.1 p.2.2 (p.1.on (enter K t v w))) ++
      own G K t v (enter K t v w) := by
  rw [spots]
  congr 1
  conv => rhs; rw [← List.attach_map_subtype_val (parts G K t v), List.flatMap_map]

/-- **Every rule at every place is checked, and nothing else.** -/
theorem mem_spots (G : Guards) (K : Kinds) (t : CTy) (v : Value) (w : Where) (sp : Spot) :
    sp ∈ spots G K t v w ↔ ∃ u x y, Place G K t v w u x y ∧ sp ∈ own G K u x y := by
  constructor
  · intro h
    rw [spots_order, List.mem_append, List.mem_flatMap] at h
    rcases h with ⟨⟨s, t', v'⟩, hp, h⟩ | h
    · obtain ⟨u, x, y, hpl, ho⟩ := (mem_spots G K t' v' _ sp).1 h
      exact ⟨u, x, y, .inside hp hpl, ho⟩
    · exact ⟨t, v, _, .here t v w, h⟩
  · rintro ⟨u, x, y, hp, ho⟩
    induction hp with
    | here t v w => rw [spots_order, List.mem_append]; exact .inr ho
    | inside hp _ ih =>
      rw [spots_order, List.mem_append, List.mem_flatMap]
      exact .inl ⟨_, hp, ih ho⟩
termination_by (sizeOf v, sizeOf t)
decreasing_by
  rcases parts_size hp with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

theorem mem_broken {call : Nat → List Value → Except Failure Value} :
    ∀ {ss : List Spot} {es : List Entry}, broken call ss = .ok es →
      (∀ e, e ∈ es ↔ ∃ s ∈ ss, s.holds call = .ok false ∧ e = s.entry) ∧
      ∀ s ∈ ss, ∃ b, s.holds call = .ok b
  | [], es, h => by cases h; simp
  | s :: ss, es, h => by
    simp only [broken, bind, Except.bind, pure, Except.pure] at h
    cases hs : s.holds call with
    | error => simp [hs] at h
    | ok b =>
      cases hr : broken call ss with
      | error => simp [hs, hr] at h
      | ok later =>
        simp only [hs, hr, Except.ok.injEq] at h
        obtain ⟨ih, all⟩ := mem_broken hr
        refine ⟨fun e => ?_, ?_⟩
        · subst h
          cases b <;> simp [ih, hs]
        · intro s' hm
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨b, hs⟩
          · exact all s' hm

/-- **The list has every broken invariant and nothing else** (SPEC §7.37.2):
an entry is in it exactly when a rule of the type at some place of the value is
false there. -/
theorem mem_check {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} {es : List Entry} (h : check G K call t v = .ok es) (e : Entry) :
    e ∈ es ↔ ∃ u x y s, Place G K t v {} u x y ∧ s ∈ own G K u x y ∧
      s.holds call = .ok false ∧ e = s.entry := by
  rw [(mem_broken h).1 e]
  constructor
  · rintro ⟨s, hs, hf, rfl⟩
    obtain ⟨u, x, y, hp, ho⟩ := (mem_spots G K t v {} s).1 hs
    exact ⟨u, x, y, s, hp, ho, hf, rfl⟩
  · rintro ⟨u, x, y, s, hp, ho, hf, rfl⟩
    exact ⟨s, (mem_spots G K t v {} s).2 ⟨u, x, y, hp, ho⟩, hf, rfl⟩

/-- **The command goes on exactly when everything holds**: nothing is listed
exactly when every rule holds at every place of the value. -/
theorem check_nil {G : Guards} {K : Kinds} {call : Nat → List Value → Except Failure Value}
    {t : CTy} {v : Value} : check G K call t v = .ok [] ↔
      ∀ u x y, Place G K t v {} u x y → ∀ s ∈ own G K u x y, s.holds call = .ok true := by
  constructor
  · intro h u x y hp s hs
    obtain ⟨b, hb⟩ := (mem_broken h).2 s ((mem_spots G K t v {} s).2 ⟨u, x, y, hp, hs⟩)
    cases b with
    | true => exact hb
    | false =>
      have := (mem_check h s.entry).2 ⟨u, x, y, s, hp, hs, hb, rfl⟩
      simp at this
  · intro h
    have all : ∀ s ∈ spots G K t v {}, s.holds call = .ok true := fun s hs => by
      obtain ⟨u, x, y, hp, ho⟩ := (mem_spots G K t v {} s).1 hs
      exact h u x y hp s ho
    unfold check
    generalize spots G K t v {} = ss at all
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [broken, all s List.mem_cons_self, ih fun s hs => all s (List.mem_cons_of_mem _ hs),
        bind, Except.bind, pure, Except.pure, ↓reduceIte]

/-- The same types, with the rules of each in some other order. -/
def Reordered (G G' : Guards) : Prop :=
  ∀ n, (G'.get n).fields = (G.get n).fields ∧ (G'.get n).states = (G.get n).states ∧
    (G.get n).rules.Perm (G'.get n).rules

theorem parts_order {G G' : Guards} (h : Reordered G G') (K : Kinds) (t : CTy) (v : Value) :
    parts G' K t v = parts G K t v := by
  unfold parts
  split <;> simp only [(h _).1, (h _).2.1]

theorem own_order {G G' : Guards} (h : Reordered G G') (K : Kinds) (t : CTy) (v : Value)
    (w : Where) : (own G K t v w).Perm (own G' K t v w) := by
  unfold own
  split
  · exact (h _).2.2.map _
  · exact (h _).2.2.map _
  · exact ((h _).2.2.map _).append_left _
  · exact .refl _

theorem flatMap_order {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (flatMap_order fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem spots_reordered {G G' : Guards} (h : Reordered G G') (K : Kinds) (t : CTy) (v : Value)
    (w : Where) : (spots G K t v w).Perm (spots G' K t v w) := by
  rw [spots_order, spots_order, parts_order h]
  exact (flatMap_order fun p hp => spots_reordered h K p.2.1 p.2.2 _).append (own_order h K t v _)
termination_by (sizeOf v, sizeOf t)
decreasing_by
  rcases parts_size (s := p.1) (t' := p.2.1) (v' := p.2.2) hp with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

theorem broken_order {call : Nat → List Value → Except Failure Value} {ss ss' : List Spot}
    (h : ss.Perm ss') :
    ∀ {es : List Entry}, broken call ss = .ok es → ∃ es', broken call ss' = .ok es' ∧ es.Perm es' := by
  have two : ∀ {s : Spot} {ss : List Spot} {es : List Entry}, broken call (s :: ss) = .ok es ↔
      ∃ b later, s.holds call = .ok b ∧ broken call ss = .ok later ∧
        es = if b then later else s.entry :: later := by
    intro s ss es
    simp only [broken, bind, Except.bind, pure, Except.pure]
    cases s.holds call <;> cases broken call ss <;> simp [eq_comm]
  induction h with
  | nil => intro es h; exact ⟨es, h, .refl _⟩
  | cons s _ ih =>
    intro es h
    obtain ⟨b, later, hs, hl, rfl⟩ := two.1 h
    obtain ⟨later', hl', hp⟩ := ih hl
    refine ⟨_, two.2 ⟨b, later', hs, hl', rfl⟩, ?_⟩
    cases b
    · exact hp.cons _
    · exact hp
  | swap s s' _ =>
    intro es h
    obtain ⟨b, _, hs, hl, rfl⟩ := two.1 h
    obtain ⟨b', later, hs', hl', rfl⟩ := two.1 hl
    refine ⟨_, two.2 ⟨b', _, hs', two.2 ⟨b, later, hs, hl', rfl⟩, rfl⟩, ?_⟩
    cases b <;> cases b'
    · exact .swap ..
    all_goals exact .refl _
  | trans _ _ ih ih' =>
    intro es h
    obtain ⟨_, h', hp⟩ := ih h
    obtain ⟨es', h'', hp'⟩ := ih' h'
    exact ⟨es', h'', hp.trans hp'⟩

/-- **The order of the rules never matters** (SPEC §7.19.9): with the rules of
every type in another order, the same are broken, and where one could not be
worked out, one cannot. -/
theorem check_order {G G' : Guards} (h : Reordered G G') {K : Kinds}
    {call : Nat → List Value → Except Failure Value} {t : CTy} {v : Value} {es : List Entry}
    (hc : check G K call t v = .ok es) : ∃ es', check G' K call t v = .ok es' ∧ es.Perm es' :=
  broken_order (spots_reordered h K t v {}) hc

end Entia.Results
