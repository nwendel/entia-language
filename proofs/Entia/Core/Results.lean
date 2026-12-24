import Entia.Core.Value

/-!
# What an operation gives is checked at the boundary (SPEC.md §7.37, R1)

A value an operation of an effect gives back to a command (`FileDb.get`
reading `db.json`, `FileDb.all`, `Console.ask`, ...) comes from outside the
program: nothing proved it. Before the command sees it, it is checked
against every invariant of its type, at every place inside it: the rules of
a refinement, the invariants of a value, of an entity and of an aggregate,
and that no two entities of one type in an aggregate share an identity. When one
or more do not hold, the command fails with `BrokenInvariant`, listing
every broken one with the place it was found (SPEC §7.37.2).

The rule is one for every operation and every type: what is checked follows
from the type the operation declares, never from the effect or the
operation's name. This file states it on a model of a type that keeps only
what the check reads:

* a type (`CTy`) has a name, its own rules (each a name and whether a
  value keeps it) and its **parts**: for a value of the type, the values
  inside it, each with a label (a field's name, `[2]` for an element,
  `[L1]` for an entity by its identity) and the type of that part;
* a value's **places** (`Place`) are the value itself and, inside each
  part, the places of that part, with the labels on the way as their path.

What is proved:

- `mem_broken`: an entry is in the list exactly when it names a place of
  the value and one of that place's rules that does not hold there: the
  list has every broken invariant and nothing else;
- `broken_nil`: the list is empty, and the command goes on, exactly when
  every rule holds at every place;
- `broken_order`: the parts of a value are listed before its own rules, in
  the order the type gives them (base-most refinement first is the order of
  `rules`).

TRUSTED DEFINITIONS: `Rule`, `CTy`, `Entry`, `broken` (with `brokenParts`,
`brokenEach`), `Place`. They are §7.37.2; review them like spec text. That
`crates/entia_codegen` builds, for each type, a check with these parts and
rules is tested by the conformance cases of `conformance/results`.
-/

namespace Entia.Results
open Entia.Run

/-- A rule of a type: its name and whether a value keeps it. -/
structure Rule where
  name : String
  holds : Value → Bool

/-- What the check knows of a type: its name, the values inside a value of
it (each labelled, with its own type), and its own rules, in order. -/
inductive CTy where
  | mk (typeName : String) (parts : List ((Value → List (String × Value)) × CTy))
      (rules : List Rule)

/-- One broken invariant: where it was found, the type whose rule it is,
and the rule's name. -/
structure Entry where
  path : List String
  typeName : String
  invariant : String
  deriving DecidableEq, Repr

/-- The entries of the rules of `rules` a value breaks at `path`. -/
def own (path : List String) (typeName : String) (rules : List Rule) (v : Value) :
    List Entry :=
  (rules.filter (fun r => !r.holds v)).map (fun r => ⟨path, typeName, r.name⟩)

mutual
/-- Every invariant the value `v` of type `t`, found at `path`, breaks:
first those inside its parts, in order, then its own. -/
def broken : CTy → List String → Value → List Entry
  | .mk name parts rules, path, v => brokenParts parts path v ++ own path name rules v
termination_by t => (sizeOf t, 0)

def brokenParts : List ((Value → List (String × Value)) × CTy) → List String → Value →
    List Entry
  | [], _, _ => []
  | (pick, t) :: rest, path, v => brokenEach t path (pick v) ++ brokenParts rest path v
termination_by ps => (sizeOf ps, 0)

def brokenEach : CTy → List String → List (String × Value) → List Entry
  | _, _, [] => []
  | t, path, (label, w) :: ws => broken t (path ++ [label]) w ++ brokenEach t path ws
termination_by t _ ws => (sizeOf t, ws.length + 1)
end

/-- `Place t v p u w`: inside the value `v` of type `t`, at the path `p`,
there is the value `w` of type `u`. -/
inductive Place : CTy → Value → List String → CTy → Value → Prop where
  | here (t : CTy) (v : Value) : Place t v [] t v
  | inside {name : String} {parts : List ((Value → List (String × Value)) × CTy)}
      {rules : List Rule} {v : Value} {pick : Value → List (String × Value)} {u : CTy}
      {label : String} {w : Value} {p : List String} {t' : CTy} {x : Value} :
      (pick, u) ∈ parts → (label, w) ∈ pick v → Place u w p t' x →
      Place (.mk name parts rules) v (label :: p) t' x

/-- A rule of the type at a place does not hold there. -/
def Breaks (t : CTy) (v : Value) (e : Entry) : Prop :=
  ∃ p name parts rules x r, Place t v p (.mk name parts rules) x ∧ r ∈ rules ∧
    r.holds x = false ∧ e = ⟨p, name, r.name⟩

theorem mem_own {path : List String} {name : String} {rules : List Rule} {v : Value}
    {e : Entry} :
    e ∈ own path name rules v ↔ ∃ r ∈ rules, r.holds v = false ∧ e = ⟨path, name, r.name⟩ := by
  unfold own
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨r, ⟨hr, hf⟩, rfl⟩; exact ⟨r, hr, hf, rfl⟩
  · rintro ⟨r, hr, hf, rfl⟩; exact ⟨r, ⟨hr, hf⟩, rfl⟩

/-- An entry found inside a value is about a place of it. -/
theorem mem_broken_sound : ∀ (t : CTy) (path : List String) (v : Value) (e : Entry),
    e ∈ broken t path v → ∃ p name parts rules x r, Place t v p (.mk name parts rules) x ∧
      r ∈ rules ∧ r.holds x = false ∧ e = ⟨path ++ p, name, r.name⟩
  | .mk name parts rules, path, v, e, h => by
    rw [broken, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨pick, u, hpu, label, w, hw, p, n, ps, rs, x, r, hp, hr, hf, rfl⟩ :=
        parts_sound parts path v e h
      exact ⟨label :: p, n, ps, rs, x, r, .inside hpu hw hp, hr, hf, by simp⟩
    · obtain ⟨r, hr, hf, rfl⟩ := mem_own.1 h
      exact ⟨[], name, parts, rules, v, r, .here _ _, hr, hf, by simp⟩
termination_by t => (sizeOf t, 0)
where
  parts_sound : ∀ (ps : List ((Value → List (String × Value)) × CTy)) (path : List String)
      (v : Value) (e : Entry), e ∈ brokenParts ps path v →
      ∃ pick u, (pick, u) ∈ ps ∧ ∃ label w, (label, w) ∈ pick v ∧
        ∃ p name parts rules x r, Place u w p (.mk name parts rules) x ∧ r ∈ rules ∧
          r.holds x = false ∧ e = ⟨path ++ label :: p, name, r.name⟩
    | [], _, _, _, h => by simp [brokenParts] at h
    | (pick, u) :: rest, path, v, e, h => by
      rw [brokenParts, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨label, w, hw, rest'⟩ := each_sound u path (pick v) e h
        exact ⟨pick, u, List.mem_cons_self, label, w, hw, rest'⟩
      · obtain ⟨pk, u', hm, rest'⟩ := parts_sound rest path v e h
        exact ⟨pk, u', List.mem_cons_of_mem _ hm, rest'⟩
  termination_by ps => (sizeOf ps, 0)
  each_sound : ∀ (u : CTy) (path : List String) (ws : List (String × Value)) (e : Entry),
      e ∈ brokenEach u path ws → ∃ label w, (label, w) ∈ ws ∧
        ∃ p name parts rules x r, Place u w p (.mk name parts rules) x ∧ r ∈ rules ∧
          r.holds x = false ∧ e = ⟨path ++ label :: p, name, r.name⟩
    | _, _, [], _, h => by simp [brokenEach] at h
    | u, path, (label, w) :: ws, e, h => by
      rw [brokenEach, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨p, n, ps, rs, x, r, hp, hr, hf, rfl⟩ := mem_broken_sound u (path ++ [label]) w e h
        exact ⟨label, w, List.mem_cons_self, p, n, ps, rs, x, r, hp, hr, hf, by simp⟩
      · obtain ⟨l, w', hm, rest'⟩ := each_sound u path ws e h
        exact ⟨l, w', List.mem_cons_of_mem _ hm, rest'⟩
  termination_by u _ ws => (sizeOf u, ws.length + 1)

/-- Every broken rule at a place of the value is listed. -/
theorem mem_broken_complete {t : CTy} {v : Value} {p : List String} {u : CTy} {x : Value}
    (hp : Place t v p u x) : ∀ (path : List String) {name parts rules r},
    u = .mk name parts rules → r ∈ rules → r.holds x = false →
    (⟨path ++ p, name, r.name⟩ : Entry) ∈ broken t path v := by
  induction hp with
  | here t v =>
    intro path name parts rules r hu hr hf
    subst hu
    rw [broken, List.mem_append]
    exact .inr (mem_own.2 ⟨r, hr, hf, by simp⟩)
  | @inside n ps rs v pick u label w p t' x hpu hw _ ih =>
    intro path name parts rules r hu hr hf
    rw [broken, List.mem_append]
    refine .inl (parts_mem ps path v hpu ?_)
    exact each_mem (pick v) hw (by simpa using ih (path ++ [label]) hu hr hf)
where
  each_mem : ∀ (ws : List (String × Value)) {u : CTy} {path : List String} {label : String}
      {w : Value} {e : Entry}, (label, w) ∈ ws → e ∈ broken u (path ++ [label]) w →
      e ∈ brokenEach u path ws
    | [], _, _, _, _, _, h, _ => by simp at h
    | (l, w') :: ws, u, path, label, w, e, h, he => by
      rw [brokenEach, List.mem_append]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact .inl he
      · exact .inr (each_mem ws h he)
  parts_mem : ∀ (ps : List ((Value → List (String × Value)) × CTy)) (path : List String)
      (v : Value) {pick u e}, (pick, u) ∈ ps → e ∈ brokenEach u path (pick v) →
      e ∈ brokenParts ps path v
    | [], _, _, _, _, _, h, _ => by simp at h
    | (pk, u') :: rest, path, v, pick, u, e, h, he => by
      rw [brokenParts, List.mem_append]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact .inl he
      · exact .inr (parts_mem rest path v h he)

/-- **The list has every broken invariant and nothing else**: an entry is
in it exactly when a rule of the type at some place of the value does not
hold there (SPEC §7.37.2). -/
theorem mem_broken (t : CTy) (v : Value) (e : Entry) : e ∈ broken t [] v ↔ Breaks t v e := by
  constructor
  · intro h
    obtain ⟨p, n, ps, rs, x, r, hp, hr, hf, rfl⟩ := mem_broken_sound t [] v e h
    exact ⟨p, n, ps, rs, x, r, hp, hr, hf, by simp⟩
  · rintro ⟨p, n, ps, rs, x, r, hp, hr, hf, rfl⟩
    simpa using mem_broken_complete hp [] rfl hr hf

/-- **The command goes on exactly when everything holds**: nothing is
listed exactly when every rule holds at every place of the value. -/
theorem broken_nil (t : CTy) (v : Value) :
    broken t [] v = [] ↔ ∀ p name parts rules x, Place t v p (.mk name parts rules) x →
      ∀ r ∈ rules, r.holds x = true := by
  constructor
  · intro h p n ps rs x hp r hr
    cases hf : r.holds x
    · have := (mem_broken t v ⟨p, n, r.name⟩).2 ⟨p, n, ps, rs, x, r, hp, hr, hf, rfl⟩
      simp [h] at this
    · rfl
  · intro h
    apply List.eq_nil_iff_forall_not_mem.2
    intro e he
    obtain ⟨p, n, ps, rs, x, r, hp, hr, hf, _⟩ := (mem_broken t v e).1 he
    simp [h p n ps rs x hp r hr] at hf

/-- **Order**: what is inside a value is listed before the value's own
rules, which keep the order the type gives them. -/
theorem broken_order (name : String) (parts : List ((Value → List (String × Value)) × CTy))
    (rules : List Rule) (path : List String) (v : Value) :
    broken (.mk name parts rules) path v = brokenParts parts path v ++ own path name rules v := by
  rw [broken]

end Entia.Results
