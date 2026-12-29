import Entia.Core.Keeping
import Entia.Text.Dates

/-!
# Values as JSON, and back (SPEC.md §12.4, §7.28.6)

The result of a run writes values as JSON (§12.4), and a store keeps an
aggregate as the same JSON (§7.28.6). `write` says how a value is written, and
`read` how a value of a type is read back from what a store has, which may
have been edited by hand: it gives the value, or why there is none
(`BrokenDatabase`).

What is proved:

- `read_write`: **what is written is read back**: reading what was written of a
  value of a type gives that value, where JSON tells it apart from the others
  (`Told`): in an `Option<Option<T>>` it does not (§12.4);
- `same_write`: what is written of such a value says the same as itself, so a
  store finds an identity it has.

TRUSTED DEFINITIONS: `Data`, `Data.same`, `Data.order`, `Data.compact`,
`Shape`, `Choice`, `Kinds`, `written`, `stateOfCase`, `write`, `read` and what
they are made of. They are §12.4 and §7.28.6; review them like spec text. Only
the text of a file as `Data` and back is not here (`Entia.Json`).
-/

namespace Entia.Run
open Entia.Core

/-! ## JSON -/

/-- A JSON value. The members of an object are in the order written. -/
inductive Data where
  | null
  | bool (b : Bool)
  /-- A whole number in the range of `Int`. -/
  | int (n : Int)
  /-- Any other number, as it is written. -/
  | number (written : String)
  | text (s : String)
  | list (items : List Data)
  | object (members : List (String × Data))
  deriving Repr, Inhabited

mutual
/-- In how many lists and objects the innermost part of a JSON value is. -/
def Data.levels : Data → Nat
  | .list items => itemLevels items + 1
  | .object members => memberLevels members + 1
  | _ => 0

def itemLevels : List Data → Nat
  | [] => 0
  | d :: ds => max d.levels (itemLevels ds)

def memberLevels : List (String × Data) → Nat
  | [] => 0
  | (_, d) :: ms => max d.levels (memberLevels ms)
end

/-- How deep the lists and objects of a store's file may nest (SPEC §7.28.6). -/
def fileLevels : Nat := 2000

mutual
/-- Two JSON values say the same: the order of an object's members does not
matter. -/
def Data.same : Data → Data → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .number a, .number b => a == b
  | .text a, .text b => a == b
  | .list as, .list bs => Data.sameAll as bs
  | .object as, .object bs => as.length == bs.length && Data.sameMembers as bs
  | _, _ => false

def Data.sameAll : List Data → List Data → Bool
  | [], [] => true
  | a :: as, b :: bs => Data.same a b && Data.sameAll as bs
  | _, _ => false

def Data.sameMembers : List (String × Data) → List (String × Data) → Bool
  | [], _ => true
  | (k, a) :: as, bs =>
    (match bs.lookup k with
      | some b => Data.same a b
      | none => false) && Data.sameMembers as bs
end

/-- A character inside a JSON text (SPEC §12.4). -/
def escaped (c : Char) : String :=
  if c == '"' then "\\\"" else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n" else if c == '\t' then "\\t" else if c == '\r' then "\\r"
  else if c.toNat < 32 then
    let digit (n : Nat) := (Nat.digitChar n).toString
    "\\u00" ++ digit (c.toNat / 16) ++ digit (c.toNat % 16)
  else c.toString

/-- A text as JSON. -/
def quoted (s : String) : String := "\"" ++ String.join (s.toList.map escaped) ++ "\""

mutual
/-- The JSON on one line, without blanks. -/
def Data.compact : Data → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .number s => s
  | .text s => quoted s
  | .list items => "[" ++ ",".intercalate (Data.compactAll items) ++ "]"
  | .object members => "{" ++ ",".intercalate (Data.compactMembers members) ++ "}"

def Data.compactAll : List Data → List String
  | [] => []
  | d :: ds => d.compact :: Data.compactAll ds

def Data.compactMembers : List (String × Data) → List String
  | [] => []
  | (k, d) :: ds => (quoted k ++ ":" ++ d.compact) :: Data.compactMembers ds
end

/-- The order of two texts, by their code points. -/
def textOrder (a b : String) : Ordering :=
  if Entia.Text.before a.toList b.toList then .lt
  else if Entia.Text.before b.toList a.toList then .gt else .eq

mutual
/-- The order of two identities (SPEC §7.33.4, §7.35.3): numbers by size,
texts by their code points, a value of several fields by its fields in order.
What a file has that no program wrote comes after the numbers, by its JSON. -/
def Data.order : Data → Data → Ordering
  | .int a, .int b => compare a b
  | .int _, _ => .lt
  | _, .int _ => .gt
  | .text a, .text b => textOrder a b
  | .object as, .object bs => Data.orderMembers as bs
  | a, b => textOrder a.compact b.compact

def Data.orderMembers : List (String × Data) → List (String × Data) → Ordering
  | (_, a) :: as, (_, b) :: bs =>
    match Data.order a b with
    | .eq => Data.orderMembers as bs
    | o => o
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
end

/-- `v` under the name `k`: in the place of what has it, or at the end. -/
def setNamed {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (j, w) :: ps => if j == k then (j, v) :: ps else (j, w) :: setNamed k v ps

/-- The member `name` of what is at `path`, or why there is none. -/
def Data.member (d : Data) (name path : String) : Except String Data :=
  match d with
  | .object members =>
    match members.lookup name with
    | some v => .ok v
    | none => .error s!"{path}.{name} is missing"
  | _ => .error s!"{path} is not an object"

theorem lookup_size {name : String} {v : Data} : ∀ {ms : List (String × Data)},
    ms.lookup name = some v → sizeOf v < sizeOf ms
  | [], h => by simp at h
  | (k, w) :: ms, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h; simp; omega
    · have := lookup_size h; simp; omega

theorem member_size {d v : Data} {name path : String} (h : d.member name path = .ok v) :
    sizeOf v < sizeOf d := by
  unfold Data.member at h
  split at h
  · split at h
    · rename_i hl; cases h; have := lookup_size hl; simp; omega
    · cases h
  · cases h

/-! ## What a program declares -/

/-- A declaration with fields: a value, an entity or an aggregate. `key` is
the field with its identity; a value has no `dims` and no `key`. -/
structure Shape where
  name : Name := ""
  fields : List Field := []
  dims : List Dimension := []
  key : Nat := 0
  /-- An aggregate; an entity is owned by one. -/
  aggregate : Bool := false
  /-- For the type of an aggregate that has no identity yet (SPEC §7.34), the
  name of the aggregate. -/
  draftOf : Option Name := none
  deriving Repr, Inhabited

/-- A choice: the type of each case, and its name as JSON writes it (SPEC
§7.29.6). -/
structure Choice where
  name : Name
  cases : List Ty
  names : List Name
  deriving Repr

/-- What a program declares, as far as writing and reading ask. -/
structure Kinds where
  values : List Shape := []
  choices : List Choice := []
  /-- The aggregates and entities. -/
  shapes : List Shape := []
  deriving Repr, Inhabited

def Kinds.value (K : Kinds) (n : Name) : Shape := (K.values.find? (·.name == n)).getD {}
def Kinds.choice (K : Kinds) (n : Name) : List (Ty × Name) :=
  ((K.choices.find? (·.name == n)).map fun c => c.cases.zip c.names).getD []
def Kinds.shape (K : Kinds) (n : Name) : Shape := (K.shapes.find? (·.name == n)).getD {}

/-- A name as the source has it: one of the program that a library has too ends
in a mark in the run form (SPEC §11.2.1). -/
def written (s : String) : String := String.mk (s.toList.filter (· != '\uE000'))

/-- The state that a value kept as a case is (SPEC §7.1.3): `Held` of
`OrderStatus.Held`. What is kept as a function has the name of one in front
(`above.lambda2`). -/
def stateOfCase (n : Name) : Option Name :=
  let owner := n.toList.takeWhile (· != '.')
  let state := (n.toList.dropWhile (· != '.')).drop 1
  let declared (s : List Char) : Bool :=
    s.head?.any Char.isUpper && (s.filter (· != '\uE000')).all Char.isAlphanum
  if declared owner && declared state then some (String.mk state) else none

/-- The state that a case of this type is, if it is one. -/
def stateOfType : Ty → Option Name
  | .valueRef n => stateOfCase n
  | _ => none

/-! ## Writing (SPEC §12.4) -/

/-- The members of an entity or an aggregate: its fields, the identity among
them when it has one, and its dimensions. -/
def ownMembers (s : Shape) (fields dims : List (String × Data)) : List (String × Data) :=
  (if s.draftOf.isSome then fields.eraseIdx s.key else fields) ++ dims

mutual
/-- A value as JSON. -/
def write (K : Kinds) : Value → Data
  | .bool b => .bool b
  | .int n => .int n
  | .text s => .text s
  | .dec s => .text s
  | .none => .null
  | .some v => write K v
  | .list items => .list (writeAll K items)
  | .record n fs => .object (writeFields K (K.value n).fields fs)
  | .entity n fs ds _ => 
    .object (ownMembers (K.shape n) (writeFields K (K.shape n).fields fs) (writeDims K (K.shape n).dims ds))
  -- A state is written as an aggregate writes the one it is in (SPEC §7.1.3).
  | .case name _ (.record n fs) =>
    match stateOfCase n with
    | some state => .object (("state", .text (written state)) :: writeFields K (K.value n).fields fs)
    | none => .object [(written name, .object (writeFields K (K.value n).fields fs))]
  | .case name _ v => .object [(written name, write K v)]

def writeAll (K : Kinds) : List Value → List Data
  | [] => []
  | v :: vs => write K v :: writeAll K vs

def writeFields (K : Kinds) : List Field → List Value → List (String × Data)
  | f :: fs, v :: vs => (f.name, write K v) :: writeFields K fs vs
  | _, _ => []

def writeDims (K : Kinds) : List Dimension → List (Nat × List Value) → List (String × Data)
  | d :: ds, (s, vs) :: vals =>
    let state := d.states.getD s { name := "" }
    (d.name, .object (("state", .text (written state.name)) :: writeFields K state.fields vs)) ::
      writeDims K ds vals
  | _, _ => []
end

/-- An aggregate in a result (SPEC §12.4): the name of its type, then its
members. -/
def writeAggregate (K : Kinds) (v : Value) : Data :=
  match v, write K v with
  | .entity n .., .object members =>
    .object (("aggregate", .text (written ((K.shape n).draftOf.getD n))) :: members)
  | _, _ => .null

/-! ## Reading (SPEC §7.28.6) -/

/-- The first of `cases` with this name, by its place, and its type. -/
def caseNamed (name : String) : Nat → List (Ty × Name) → Option (Nat × Ty × Name)
  | _, [] => none
  | i, (t, n) :: rest =>
    if written ((stateOfType t).getD n) == name then some (i, t, n) else caseNamed name (i + 1) rest

/-- The first of `states` with this name, by its place. -/
def stateNamed (name : String) : Nat → List State → Option (Nat × State)
  | _, [] => none
  | i, s :: rest => if written s.name == name then some (i, s) else stateNamed name (i + 1) rest

/-- The text of what is at `path`, when `one` makes something of it. -/
def readText (one : List Char → Option (List Char)) (what path : String) : Data → Except String String
  | .text s =>
    match one s.toList with
    | some t => .ok (String.mk t)
    | none => .error s!"{path} is not {what}"
  | _ => .error s!"{path} is not {what}"

/-- The text itself, where `p` holds of it. -/
def only (p : List Char → Bool) (s : List Char) : Option (List Char) := if p s then some s else none

mutual
/-- The value of type `t` that is at `path`, or why there is none. -/
def read (K : Kinds) (t : Ty) (path : String) (d : Data) : Except String Value :=
  match t with
  | .bool => match d with
    | .bool b => .ok (.bool b)
    | _ => .error s!"{path} is not a `Bool`"
  | .int => match d with
    | .int n => .ok (.int n)
    | _ => .error s!"{path} is not an `Int`"
  | .string => .text <$> readText some "a text" path d
  | .decimal => .dec <$> readText (only Entia.Text.isDecimal) "a `Decimal`" path d
  | .date => .text <$> readText (only Entia.Text.isDate) "a `Date`" path d
  | .instant =>
    .text <$> readText (fun s => (only Entia.Text.isInstant s).map Entia.Text.oneWay) "an `Instant`" path d
  | .option t => match d with
    | .null => .ok .none
    | d => .some <$> read K t path d
  | .list t => match d with
    | .list items => .list <$> readItems K t path 0 items
    | _ => .error s!"{path} is not a list"
  | .valueRef n => .record n <$> readFields K (K.value n).fields path d
  | .entityRef n => do
    let s := K.shape n
    let fields ← readFields K s.fields path d
    let dims ← readDims K s.dims path d
    return .entity n fields dims
  | .choice n =>
    let cases := K.choice n
    if cases.any (fun c => (stateOfType c.1).isSome) then
      match d.member "state" path with
      | .error why => .error why
      | .ok w =>
        match readText some "a text" s!"{path}.state" w with
        | .error why => .error why
        | .ok name =>
          match caseNamed name 0 cases with
          | some (i, .valueRef m, name) =>
            (.case name i ∘ .record m) <$> readFields K (K.value m).fields path d
          | _ => .error s!"{path} is a state that is not declared"
    else
      match d with
      | .object [(name, w)] =>
        match caseNamed name 0 cases with
        | some (i, t, own) => .case own i <$> read K t s!"{path}.{name}" w
        | none => .error s!"{path} is a case that is not declared"
      | _ => .error s!"{path} is not a case of a choice"
termination_by (sizeOf d, 1, sizeOf t)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)

def readItems (K : Kinds) (t : Ty) (path : String) (i : Nat) (items : List Data) :
    Except String (List Value) :=
  match items with
  | [] => .ok []
  | d :: ds => do
    let v ← read K t s!"{path}[{i}]" d
    let vs ← readItems K t path (i + 1) ds
    return v :: vs
termination_by (sizeOf items, 0, 0)
decreasing_by all_goals (simp_wf; apply Prod.Lex.left; omega)

def readFields (K : Kinds) (fs : List Field) (path : String) (d : Data) : Except String (List Value) :=
  match fs with
  | [] => .ok []
  | f :: fs =>
    match _h : d.member f.name path with
    | .error why => .error why
    | .ok w => do
      let v ← read K f.ty s!"{path}.{f.name}" w
      let vs ← readFields K fs path d
      return v :: vs
termination_by (sizeOf d, 0, sizeOf fs)
decreasing_by
  · have := member_size _h; exact Prod.Lex.left _ _ this
  · simp_wf; apply Prod.Lex.right; apply Prod.Lex.right; omega

def readDims (K : Kinds) (ds : List Dimension) (path : String) (d : Data) :
    Except String (List DimVal) :=
  match ds with
  | [] => .ok []
  | dim :: ds =>
    match _h : d.member dim.name path with
    | .error why => .error why
    | .ok w => do
      let name ← readText some "a text" s!"{path}.{dim.name}.state"
        (← w.member "state" s!"{path}.{dim.name}")
      match stateNamed name 0 dim.states with
      | none => .error s!"{path}.{dim.name} is a state that is not declared"
      | some (i, state) =>
        let fields ← readFields K state.fields s!"{path}.{dim.name}" w
        let rest ← readDims K ds path d
        return (i, fields) :: rest
termination_by (sizeOf d, 0, sizeOf ds)
decreasing_by
  · have := member_size _h; exact Prod.Lex.left _ _ this
  · simp_wf; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

/-! ## What is proved -/

/-- No two of the members have one name. -/
def Apart (members : List (String × Data)) : Prop := (members.map (·.1)).Nodup

mutual
/-- `v` is a value of the type `t` that JSON tells apart from every other: its
texts are of their types, no two members of an object have one name, the names
of the cases of a choice differ, and what an `Option` holds is not itself
written as `null` (SPEC §12.4). -/
def Told (K : Kinds) : Ty → Value → Prop
  | .bool, .bool _ => True
  | .int, .int _ => True
  | .string, .text _ => True
  | .decimal, .dec s => Entia.Text.isDecimal s.toList = true
  | .date, .text s => Entia.Text.isDate s.toList = true
  | .instant, .text s =>
    Entia.Text.isInstant s.toList = true ∧ Entia.Text.oneWay s.toList = s.toList
  | .option _, .none => True
  | .option t, .some v => Told K t v ∧ write K v ≠ .null
  | .list t, .list items => ToldAll K t items
  | .valueRef n, .record m fs =>
    m = n ∧ Apart (writeFields K (K.value n).fields fs) ∧ ToldFields K (K.value n).fields fs
  | .entityRef n, .entity m fs ds holder =>
    m = n ∧ holder = .nobody ∧ (K.shape n).draftOf = none ∧
      Apart (writeFields K (K.shape n).fields fs ++ writeDims K (K.shape n).dims ds) ∧
      ToldFields K (K.shape n).fields fs ∧ ToldDims K (K.shape n).dims ds
  | .choice n, .case name i (.record m fs) =>
    match stateOfCase m with
    | some state =>
      (K.choice n).any (fun c => (stateOfType c.1).isSome) = true ∧
        caseNamed (written state) 0 (K.choice n) = some (i, .valueRef m, name) ∧
        Apart (("state", .text (written state)) :: writeFields K (K.value m).fields fs) ∧
        ToldFields K (K.value m).fields fs
    | none =>
      (K.choice n).any (fun c => (stateOfType c.1).isSome) = false ∧
        caseNamed (written name) 0 (K.choice n) = some (i, .valueRef m, name) ∧
        Apart (writeFields K (K.value m).fields fs) ∧ ToldFields K (K.value m).fields fs
  | .choice n, .case name i v =>
    (K.choice n).any (fun c => (stateOfType c.1).isSome) = false ∧
      ∃ t, caseNamed (written name) 0 (K.choice n) = some (i, t, name) ∧ Told K t v
  | _, _ => False

def ToldAll (K : Kinds) (t : Ty) : List Value → Prop
  | [] => True
  | v :: vs => Told K t v ∧ ToldAll K t vs

def ToldFields (K : Kinds) : List Field → List Value → Prop
  | [], [] => True
  | f :: fs, v :: vs => Told K f.ty v ∧ ToldFields K fs vs
  | _, _ => False

def ToldDims (K : Kinds) : List Dimension → List (Nat × List Value) → Prop
  | [], [] => True
  | d :: ds, (i, vs) :: vals =>
    (∃ state, stateNamed (written state.name) 0 d.states = some (i, state) ∧
      d.states.getD i { name := "" } = state ∧
      Apart (("state", .text (written state.name)) :: writeFields K state.fields vs) ∧
      ToldFields K state.fields vs) ∧ ToldDims K ds vals
  | _, _ => False
end

theorem lookup_apart {name : String} {d : Data} : ∀ {ms : List (String × Data)},
    Apart ms → (name, d) ∈ ms → ms.lookup name = some d
  | (k, w) :: ms, ha, hm => by
    simp only [Apart, List.map_cons, List.nodup_cons] at ha
    rw [List.lookup_cons]
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp
    · have : (name == k) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact ha.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [this]
      exact lookup_apart ha.2 h

theorem member_apart {name path : String} {d : Data} {ms : List (String × Data)}
    (h : ms.lookup name = some d) : (Data.object ms).member name path = .ok d := by
  simp [Data.member, h]

theorem readText_only {p : List Char → Bool} {what path t : String} (h : p t.toList = true) :
    readText (only p) what path (.text t) = .ok t := by
  simp only [readText, only, h, ↓reduceIte]
  rfl

theorem readText_some {what path t : String} : readText some what path (.text t) = .ok t := rfl

/-- What a case that is no state is written as. -/
theorem write_case {K : Kinds} {name : Name} {i : Nat} {v : Value}
    (h : ∀ m fs, v = .record m fs → stateOfCase m = none) :
    write K (.case name i v) = .object [(written name, write K v)] := by
  cases v <;> first | rfl | simp only [write, h _ _ rfl]

/-- A choice with no states, from what its case is written as. -/
theorem read_case {K : Kinds} {n name : Name} {i : Nat} {t : Ty} {v : Value} {path : String}
    (hs : (K.choice n).any (fun c => (stateOfType c.1).isSome) = false)
    (hc : caseNamed (written name) 0 (K.choice n) = some (i, t, name))
    (hv : read K t s!"{path}.{written name}" (write K v) = .ok v) :
    read K (.choice n) path (.object [(written name, write K v)]) = .ok (.case name i v) := by
  rw [read]
  simp only [hs, Bool.false_eq_true, ↓reduceIte, hc, hv]
  rfl

mutual
/-- **What is written is read back** (SPEC §7.28.6): reading what was written
of a value gives that value, whatever its type. -/
theorem read_write (K : Kinds) : ∀ (v : Value) (t : Ty) (path : String), Told K t v →
    read K t path (write K v) = .ok v
  | .bool b, t, path, h => by
    cases t <;> simp only [Told] at h
    simp [read, write]
  | .int b, t, path, h => by
    cases t <;> simp only [Told] at h
    simp [read, write]
  | .text s, t, path, h => by
    cases t <;> simp only [Told] at h
    · rw [read, write, readText_some]; rfl
    · rw [read, write, readText_only h]; rfl
    · rw [read, write]
      simp only [readText, only, h.1, ↓reduceIte, Option.map_some, h.2]
      rfl
  | .dec s, t, path, h => by
    cases t <;> simp only [Told] at h
    rw [read, write, readText_only h]; rfl
  | .none, t, path, h => by
    cases t <;> simp only [Told] at h
    simp [read, write]
  | .some v, t, path, h => by
    cases t <;> simp only [Told] at h
    rename_i t
    have hv := read_write K v t path h.1
    rw [write, read]
    · rw [hv]; rfl
    · exact h.2
  | .list items, t, path, h => by
    cases t <;> simp only [Told] at h
    rename_i t
    rw [write, read, readItems_write K items t path 0 h]; rfl
  | .record m fs, t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨rfl, ha, hf⟩ := h
    rw [write, read, readFields_write K fs _ path _ hf fun _ _ hm => lookup_apart ha hm]; rfl
  | .entity m fs ds holder, t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨rfl, rfl, hd, ha, hf, hs⟩ := h
    rw [write, read]
    simp only [ownMembers, hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [readFields_write K fs _ path _ hf fun _ _ hm => lookup_apart ha (List.mem_append_left _ hm),
      readDims_write K ds _ path _ hs fun _ _ hm => lookup_apart ha (List.mem_append_right _ hm)]
    rfl
  | .case name i (.record m fs), t, path, h => by
    cases t <;> simp only [Told] at h
    rename_i n
    split at h
    · rename_i state hst
      obtain ⟨hs, hc, ha, hf⟩ := h
      simp only [write, hst]
      rw [read.eq_def]
      simp only [hs, ↓reduceIte, Data.member, List.lookup_cons, beq_self_eq_true, readText_some, hc]
      rw [readFields_write K fs _ path _ hf fun _ _ hm => lookup_apart ha (List.mem_cons_of_mem _ hm)]
      rfl
    · rename_i hst
      obtain ⟨hs, hc, ha, hf⟩ := h
      rw [write_case fun _ _ e => by cases e; exact hst]
      refine read_case hs hc ?_
      rw [write, read, readFields_write K fs _ _ _ hf fun _ _ hm => lookup_apart ha hm]; rfl
  | .case name i (.bool b), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.int b), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.text s), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.dec s), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.none), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.some v), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.list vs), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.entity m fs ds a), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)
  | .case name i (.case m j v), t, path, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact read_case hs hc (read_write K _ t _ hv)

theorem readItems_write (K : Kinds) : ∀ (vs : List Value) (t : Ty) (path : String) (i : Nat),
    ToldAll K t vs → readItems K t path i (writeAll K vs) = .ok vs
  | [], t, path, i, _ => by rw [writeAll, readItems]
  | v :: vs, t, path, i, h => by
    simp only [ToldAll] at h
    rw [writeAll, readItems, read_write K v t _ h.1, readItems_write K vs t path (i + 1) h.2]; rfl

theorem readFields_write (K : Kinds) : ∀ (vs : List Value) (fs : List Field) (path : String)
    (ms : List (String × Data)), ToldFields K fs vs →
    (∀ name d, (name, d) ∈ writeFields K fs vs → ms.lookup name = some d) →
    readFields K fs path (.object ms) = .ok vs
  | [], fs, path, ms, h, _ => by
    cases fs <;> simp only [ToldFields] at h
    rw [readFields]
  | v :: vs, fs, path, ms, h, hm => by
    cases fs <;> simp only [ToldFields] at h
    rename_i f fs
    simp only [writeFields, List.mem_cons] at hm
    have hw := member_apart (path := path) (hm f.name _ (.inl rfl))
    rw [readFields]
    split
    · rename_i he; rw [hw] at he; cases he
    · rename_i w he
      rw [hw] at he
      cases he
      rw [read_write K v f.ty _ h.1,
        readFields_write K vs fs path ms h.2 fun n d hd => hm n d (.inr hd)]
      rfl

theorem readDims_write (K : Kinds) : ∀ (vals : List (Nat × List Value)) (ds : List Dimension)
    (path : String) (ms : List (String × Data)), ToldDims K ds vals →
    (∀ name d, (name, d) ∈ writeDims K ds vals → ms.lookup name = some d) →
    readDims K ds path (.object ms) = .ok vals
  | [], ds, path, ms, h, _ => by
    cases ds <;> simp only [ToldDims] at h
    rw [readDims]
  | (i, vs) :: vals, ds, path, ms, h, hm => by
    cases ds <;> simp only [ToldDims] at h
    rename_i d ds
    obtain ⟨⟨state, hn, hg, ha, hf⟩, hr⟩ := h
    simp only [writeDims, hg, List.mem_cons] at hm
    have hw := member_apart (path := path) (hm d.name _ (.inl rfl))
    rw [readDims]
    split
    · rename_i he; rw [hw] at he; cases he
    · rename_i w he
      rw [hw] at he
      cases he
      have h1 := readFields_write K vs state.fields s!"{path}.{d.name}" _ hf
        fun _ _ hd => lookup_apart ha (List.mem_cons_of_mem _ hd)
      have h2 := readDims_write K vals ds path ms hr fun n d hd => hm n d (.inr hd)
      simp only [Data.member, List.lookup_cons, beq_self_eq_true, bind, Except.bind, readText_some,
        hn, h1, h2]
      rfl
end

theorem sameMembers_append (cs : List (String × Data)) : ∀ as bs : List (String × Data),
    Data.sameMembers (as ++ bs) cs = (Data.sameMembers as cs && Data.sameMembers bs cs)
  | [], bs => by simp [Data.sameMembers]
  | (k, a) :: as, bs => by
    simp only [List.cons_append, Data.sameMembers, sameMembers_append cs as bs, Bool.and_assoc]

theorem same_one {k : String} {d : Data} (h : d.same d = true) :
    (Data.object [(k, d)]).same (.object [(k, d)]) = true := by
  simp [Data.same, Data.sameMembers, h]

mutual
/-- What is written of a value says the same as itself. -/
theorem same_write (K : Kinds) : ∀ (v : Value) (t : Ty), Told K t v →
    (write K v).same (write K v) = true
  | .bool b, t, h => by simp [write, Data.same]
  | .int b, t, h => by simp [write, Data.same]
  | .text s, t, h => by simp [write, Data.same]
  | .dec s, t, h => by simp [write, Data.same]
  | .none, t, h => by simp [write, Data.same]
  | .some v, t, h => by
    cases t <;> simp only [Told] at h
    rw [write]
    exact same_write K v _ h.1
  | .list items, t, h => by
    cases t <;> simp only [Told] at h
    rw [write, Data.same]
    exact same_writeAll K items _ h
  | .record m fs, t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨rfl, ha, hf⟩ := h
    simp only [write, Data.same, beq_self_eq_true, Bool.true_and]
    exact same_writeFields K fs _ _ hf fun _ _ hm => lookup_apart ha hm
  | .entity m fs ds holder, t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨rfl, rfl, hd, ha, hf, hs⟩ := h
    simp only [write, ownMembers, hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Data.same,
      beq_self_eq_true, Bool.true_and, sameMembers_append, Bool.and_eq_true]
    exact ⟨same_writeFields K fs _ _ hf fun _ _ hm => lookup_apart ha (List.mem_append_left _ hm),
      same_writeDims K ds _ _ hs fun _ _ hm => lookup_apart ha (List.mem_append_right _ hm)⟩
  | .case name i (.record m fs), t, h => by
    cases t <;> simp only [Told] at h
    split at h
    · rename_i state hst
      obtain ⟨hs, hc, ha, hf⟩ := h
      simp only [write, hst, Data.same, Data.sameMembers, List.lookup_cons, beq_self_eq_true,
        Bool.true_and]
      exact same_writeFields K fs _ _ hf fun _ _ hm => lookup_apart ha (List.mem_cons_of_mem _ hm)
    · rename_i hst
      obtain ⟨hs, hc, ha, hf⟩ := h
      simp only [write, hst, Data.same, Data.sameMembers, List.lookup_cons, beq_self_eq_true,
        Bool.true_and, Bool.and_true]
      exact same_writeFields K fs _ _ hf fun _ _ hm => lookup_apart ha hm
  | .case name i (.bool b), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.int b), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.text s), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.dec s), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.none), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.some v), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.list vs), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.entity m fs ds a), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)
  | .case name i (.case m j v), t, h => by
    cases t <;> simp only [Told] at h
    obtain ⟨hs, t, hc, hv⟩ := h
    rw [write_case fun _ _ e => by cases e]
    exact same_one (same_write K _ t hv)

theorem same_writeAll (K : Kinds) : ∀ (vs : List Value) (t : Ty), ToldAll K t vs →
    Data.sameAll (writeAll K vs) (writeAll K vs) = true
  | [], t, _ => by simp [writeAll, Data.sameAll]
  | v :: vs, t, h => by
    simp only [ToldAll] at h
    simp only [writeAll, Data.sameAll, Bool.and_eq_true]
    exact ⟨same_write K v t h.1, same_writeAll K vs t h.2⟩

theorem same_writeFields (K : Kinds) : ∀ (vs : List Value) (fs : List Field)
    (ms : List (String × Data)), ToldFields K fs vs →
    (∀ name d, (name, d) ∈ writeFields K fs vs → ms.lookup name = some d) →
    Data.sameMembers (writeFields K fs vs) ms = true
  | [], fs, ms, h, _ => by cases fs <;> simp [writeFields, Data.sameMembers]
  | v :: vs, fs, ms, h, hm => by
    cases fs <;> simp only [ToldFields] at h
    rename_i f fs
    simp only [writeFields, List.mem_cons] at hm
    simp only [writeFields, Data.sameMembers, hm f.name _ (.inl rfl), Bool.and_eq_true]
    exact ⟨same_write K v _ h.1, same_writeFields K vs fs ms h.2 fun n d hd => hm n d (.inr hd)⟩

theorem same_writeDims (K : Kinds) : ∀ (vals : List (Nat × List Value)) (ds : List Dimension)
    (ms : List (String × Data)), ToldDims K ds vals →
    (∀ name d, (name, d) ∈ writeDims K ds vals → ms.lookup name = some d) →
    Data.sameMembers (writeDims K ds vals) ms = true
  | [], ds, ms, h, _ => by cases ds <;> simp [writeDims, Data.sameMembers]
  | (i, vs) :: vals, ds, ms, h, hm => by
    cases ds <;> simp only [ToldDims] at h
    rename_i d ds
    obtain ⟨⟨state, hn, hg, ha, hf⟩, hr⟩ := h
    simp only [writeDims, hg, List.mem_cons] at hm
    simp only [writeDims, hg, Data.sameMembers, hm d.name _ (.inl rfl), Data.same,
      List.lookup_cons, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
    exact ⟨same_writeFields K vs _ _ hf fun _ _ hd => lookup_apart ha (List.mem_cons_of_mem _ hd),
      same_writeDims K vals ds ms hr fun n d hd => hm n d (.inr hd)⟩
end

end Entia.Run
