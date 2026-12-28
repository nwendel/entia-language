import Entia.Core.Data

/-!
# The stores of a command (SPEC.md §7.28)

A store (`FileDb`, `MemoryDb`) keeps the aggregates of a program, per type,
each as the JSON a result writes it as (§12.4). This is what one holds and
what its operations do to that; every store is this one, whatever keeps it
between runs (`Entia.Effects.Host`). It is a model as `Entia.Effects.World` is
one of the terminal, and the reference executor runs it.

What is proved:

- `has_put`, `has_take`: a store has an aggregate after it was given it (its
  identity is one JSON tells apart, `Told`), and
  none with that identity after a deletion took it out;
- `next_new`: the number a store gives (§7.34.5) is one no aggregate it holds
  has;
- `next_take`: nor is it one a deletion took out;
- `all_apart`: no two that `all` gives have the same identity, which the proofs
  of a command use (§7.28.8).

TRUSTED DEFINITIONS: `Kept`, `Store` and its operations (`listed`, `find`, `one`,
`next`, `put`, `take`, `all`, `ofData`, `toData`). They are §7.28.3 to §7.28.6
and §7.34.5; review them like spec text.
-/

namespace Entia.Run
open Entia.Core

/-- The aggregates of one type in a store (SPEC §7.28.6). -/
inductive Kept where
  /-- The aggregates, each with its identity among its members. -/
  | listed (items : List Data)
  /-- A type the file has as an object: no aggregates when it is empty, and
  otherwise not a store's; kept as it is while the program does not use the
  type. -/
  | object (members : List (String × Data))
  deriving Repr, Inhabited

/-- What a store holds: the types in the order each first got an aggregate. -/
structure Store where
  types : List (String × Kept) := []
  /-- Per identity field (`Order/id`), the highest number a deletion took out,
  when that was above every one kept (SPEC §7.34.5). -/
  given : List (String × Int) := []
  /-- The run changed it. -/
  changed : Bool := false
  deriving Repr, Inhabited

/-- The aggregates a store is asked for: those of one type, by the member with
their identity (SPEC §7.33.6). -/
structure Asked where
  type : String
  identity : String
  deriving Repr, DecidableEq

/-- The identity of an aggregate a store holds. -/
def Asked.of (a : Asked) (item : Data) : Data :=
  match item with
  | .object members => (members.lookup a.identity).getD .null
  | _ => .null

/-- The identity as a whole number, when it is one. -/
def Asked.number (a : Asked) (item : Data) : Option Int :=
  match a.of item with
  | .int n => some n
  | _ => none

/-- `item` is the one with the identity `key`, which the program wrote: members
of the item's identity that it does not know are ignored (SPEC §7.28.6). -/
def Asked.is (a : Asked) (key item : Data) : Bool :=
  match key, a.of item with
  | .object ks, .object ms => Data.sameMembers ks ms
  | k, i => k.same i

/-- The two have the same identity: a member of it that only one has is none
that the program knows, or the aggregate cannot be read. -/
def Asked.alike (a : Asked) (x y : Data) : Bool :=
  match a.of x, a.of y with
  | .object as, .object bs => as.all fun (k, v) =>
    match bs.lookup k with
    | some w => v.same w
    | none => true
  | v, w => v.same w

/-- One that another after it is alike. -/
def Asked.twice (a : Asked) : List Data → Option Data
  | [] => none
  | d :: ds => if ds.any (a.alike d) then some d else a.twice ds

/-- Why a store gives none of some that have one identity. -/
def Asked.isTwice (a : Asked) (item : Data) : String :=
  s!"{a.type}/{(a.of item).compact} is there more than once"

/-- The highest of some numbers, and 0 at least. -/
def highest (ns : List Int) : Int := ns.foldr max 0

namespace Store

/-- The aggregates of a type, or why the store has none it can give. -/
def listed (s : Store) (type : String) : Except String (List Data) :=
  match s.types.lookup type with
  | none => .ok []
  | some (.listed items) => .ok items
  | some (.object []) => .ok []
  | some (.object _) => .error (s!"`{type}` is an object in the file; a type is kept as a list " ++
      "of its aggregates, each with its identity")

/-- The aggregate with the identity `key`. -/
def find (s : Store) (a : Asked) (key : Data) : Except String (Option Data) := do
  return (← s.listed a.type).find? (a.is key)

/-- Whether there is one with the identity `key`. -/
def has (s : Store) (a : Asked) (key : Data) : Except String Bool := do
  return (← s.find a key).isSome

/-- As `find`, where there is no other with that identity (SPEC §7.33.5). -/
def one (s : Store) (a : Asked) (key : Data) : Except String (Option Data) := do
  match (← s.listed a.type).filter (a.is key) with
  | [] => return none
  | [item] => return some item
  | item :: _ => throw (a.isTwice item)

/-- The highest number a deletion took out. -/
def taken (s : Store) (a : Asked) : Int := (s.given.lookup s!"{a.type}/{a.identity}").getD 0

/-- The number the next new aggregate gets as its identity (SPEC §7.34.5): one
more than the highest one the store has had. -/
def next (s : Store) (a : Asked) : Except String Int := do
  let n := max (highest ((← s.listed a.type).filterMap a.number)) (s.taken a) + 1
  if n ≤ Entia.Text.maxInt then return n
  else throw s!"`{a.type}` has no number left for a new `{a.identity}`"

/-- In the order of their identities (SPEC §7.33.4). -/
def sorted (a : Asked) (items : List Data) : List Data :=
  items.mergeSort fun x y => Data.order (a.of x) (a.of y) != .gt

/-- `item` in the place of the first with its identity, or after the others. -/
def replace (a : Asked) (item : Data) : List Data → List Data
  | [] => [item]
  | d :: ds => if a.is (a.of item) d then item :: ds else d :: replace a item ds

/-- Keeps an aggregate, in the place of the one with its identity when there
is one (SPEC §7.28.3). -/
def put (s : Store) (a : Asked) (item : Data) : Except String Store := do
  let items := sorted a (replace a item (← s.listed a.type))
  return { s with types := setNamed a.type (.listed items) s.types, changed := true }

/-- Takes the aggregate with the identity `key` out; `none` when there is none
(SPEC §7.28.3). The highest number the store had is remembered when it is
gone, so it is never given again (§7.34.5). -/
def take (s : Store) (a : Asked) (key : Data) : Except String (Option Store) := do
  let items ← s.listed a.type
  if !items.any (a.is key) then return none
  let kept := items.filter fun item => !a.is key item
  let types := setNamed a.type (.listed kept) s.types
  let had := max (highest (items.filterMap a.number)) (s.taken a)
  let given :=
    if highest (kept.filterMap a.number) < had then setNamed s!"{a.type}/{a.identity}" had s.given
    else s.given
  return some { types, given, changed := true }

/-- Every aggregate of a type, in the order of their identities, which are all
different (SPEC §7.33.5). -/
def all (s : Store) (a : Asked) : Except String (List Data) := do
  let items ← s.listed a.type
  if let some item := a.twice (sorted a items) then throw (a.isTwice item)
  return sorted a items

/-- What a file with this JSON holds, or why it is not a store's. -/
def ofData : Data → Except String Store
  | .object members => do
    let mut s : Store := {}
    for (type, d) in members do
      if type.contains '/' then
        match d, (type.splitOn "/").length with
        | .int n, 2 => s := { s with given := s.given ++ [(type, n)] }
        | _, _ => throw s!"`{type}` is not the highest number given"
      else match d with
        | .list items =>
          let object : Data → Bool
            | .object _ => true
            | _ => false
          if let some i := items.findIdx? (!object ·) then throw s!"`{type}[{i}]` is not an object"
          s := { s with types := s.types ++ [(type, .listed items)] }
        | .object members => s := { s with types := s.types ++ [(type, .object members)] }
        | _ => throw s!"`{type}` is not a list of aggregates"
    return s
  | _ => throw "the file is not a JSON object"

/-- The JSON a file keeps of it (SPEC §7.28.6). -/
def toData (s : Store) : Data :=
  .object (s.types.map (fun (type, kept) => (type, match kept with
    | .listed items => .list items
    | .object members => .object members)) ++ s.given.map fun (name, n) => (name, .int n))

end Store

/-! ## What is proved -/

theorem lookup_setNamed {α : Type} (k : String) (v : α) :
    ∀ ps : List (String × α), (setNamed k v ps).lookup k = some v
  | [] => by simp [setNamed]
  | (j, w) :: ps => by
    unfold setNamed
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      simp [h]
    · rename_i h
      have h' : (k == j) = false := by
        simp only [beq_iff_eq] at h
        simp only [beq_eq_false_iff_ne]
        exact fun e => h e.symm
      rw [List.lookup_cons, h']
      exact lookup_setNamed k v ps

theorem le_highest {n : Int} : ∀ {ns : List Int}, n ∈ ns → n ≤ highest ns
  | m :: ns, h => by
    show n ≤ max m (highest ns)
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_highest h; omega

namespace Store

theorem mem_replace (a : Asked) (item : Data) : ∀ ds, item ∈ replace a item ds
  | [] => by simp [replace]
  | d :: ds => by
    unfold replace
    split
    · simp
    · exact List.mem_cons_of_mem _ (mem_replace a item ds)

/-- The aggregates of a type after they were set. -/
theorem listed_set (s : Store) (type : String) (items : List Data)
    (given : List (String × Int)) :
    ({ types := setNamed type (.listed items) s.types, given, changed := true } : Store).listed type =
      .ok items := by
  simp only [listed, lookup_setNamed]

/-- **A store has what it was given** (SPEC §7.28.3): after an aggregate was
kept, one with its identity is there. -/
theorem has_put {s s' : Store} {a : Asked} {item : Data} {K : Kinds} {t : Ty} {identity : Value}
    (h : s.put a item = .ok s') (hi : a.of item = write K identity) (ht : Told K t identity) :
    s'.has a (write K identity) = .ok true := by
  have hk := same_write K identity t ht
  rw [← hi] at hk ⊢
  unfold put at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [has, find, listed_set, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      List.find?_isSome]
    refine ⟨item, (List.mergeSort_perm _ _).mem_iff.2 (mem_replace a item items), ?_⟩
    unfold Asked.is
    split
    · rename_i h₁ h₂
      rw [h₁] at h₂ hk
      cases h₂
      simp only [Data.same, Bool.and_eq_true] at hk
      exact hk.2
    · exact hk

/-- **What a deletion took out is gone** (SPEC §7.28.3): the store has none
with that identity. -/
theorem has_take {s s' : Store} {a : Asked} {key : Data} (h : s.take a key = .ok (some s')) :
    s'.has a key = .ok false := by
  unfold take at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h
      simp only [has, find, listed_set, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      rw [Bool.eq_false_iff]
      simp only [ne_eq, List.find?_isSome, List.mem_filter, not_exists, not_and]
      intro x hx
      simpa using hx.2

theorem number_of_is {a : Asked} {n : Int} {item : Data} (h : a.is (.int n) item = true) :
    a.number item = some n := by
  unfold Asked.is at h
  unfold Asked.number
  generalize a.of item = have' at h ⊢
  cases have' with
  | int m => simp only [Data.same, beq_iff_eq] at h; rw [h]
  | _ => simp [Data.same] at h

theorem twice_none {a : Asked} : ∀ {ds : List Data}, a.twice ds = none →
    ds.Pairwise fun x y => a.alike x y = false
  | [], _ => .nil
  | d :: ds, h => by
    unfold Asked.twice at h
    split at h
    · cases h
    · rename_i hany
      refine .cons (fun y hy => ?_) (twice_none h)
      cases hd : a.alike d y with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨y, hy, hd⟩) hany

/-- **No two that `all` gives have the same identity** (SPEC §7.28.3), whatever
is in the file. -/
theorem all_apart {s : Store} {a : Asked} {ds : List Data} (h : s.all a = .ok ds) :
    ds.Pairwise fun x y => a.alike x y = false := by
  unfold all at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      apply twice_none
      cases ht : a.twice (sorted a items) with
      | none => rfl
      | some d => simp [ht] at hn

/-- **What `get` gives is what the store has with that identity**, when it has
one of it. -/
theorem one_eq_find {s : Store} {a : Asked} {key : Data} {found : Option Data}
    (h : s.one a key = .ok found) : s.find a key = .ok found := by
  unfold one at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind, pure, Except.pure] at h
    simp only [find, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    rw [← List.head?_filter]
    split at h
    · rename_i hf; cases h; rw [hf]; rfl
    · rename_i hf; cases h; rw [hf]; rfl
    · cases h

/-- What `next` gives, when it gives one. -/
theorem next_eq {s : Store} {a : Asked} {n : Int} (h : s.next a = .ok n) :
    ∃ items, s.listed a.type = .ok items ∧
      n = max (highest (items.filterMap a.number)) (s.taken a) + 1 := by
  unfold next at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind] at h
    split at h
    · cases h; exact ⟨items, rfl, rfl⟩
    · cases h

/-- **A new number is new** (SPEC §7.34.5): no aggregate the store holds has
it. -/
theorem next_new {s : Store} {a : Asked} {n : Int} (h : s.next a = .ok n) :
    s.has a (.int n) = .ok false := by
  obtain ⟨items, hl, hn⟩ := next_eq h
  simp only [has, find, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [Bool.eq_false_iff]
  simp only [ne_eq, List.find?_isSome, not_exists, not_and]
  intro item hi his
  have : a.number item = some n := number_of_is his
  have := le_highest (List.mem_filterMap.2 ⟨item, hi, this⟩)
  omega

/-- **A number a deletion took out is not given again** (SPEC §7.34.5). -/
theorem next_take {s s' : Store} {a : Asked} {m n : Int} (h : s.take a (.int m) = .ok (some s'))
    (hn : s'.next a = .ok n) : m < n := by
  obtain ⟨items', hl', hn⟩ := next_eq hn
  unfold take at h
  cases hl : s.listed a.type with
  | error => simp [hl, bind, Except.bind] at h
  | ok items =>
    simp only [hl, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i hany
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hany
      obtain ⟨item, hi, his⟩ := List.any_eq_true.1 hany
      have hm : a.number item = some m := number_of_is his
      have hm := le_highest (List.mem_filterMap.2 ⟨item, hi, hm⟩)
      cases h
      rw [listed_set] at hl'
      cases hl'
      simp only [taken] at hn
      split at hn
      · rw [lookup_setNamed] at hn
        simp only [Option.getD_some] at hn
        omega
      · rename_i hle
        omega

end Store

end Entia.Run
