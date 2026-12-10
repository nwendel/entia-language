import Entia.Text.Trim

/-!
# `isInt` and `toInt` (SPEC.md §7.27.2)

`isInt(text)` is true exactly when the text, without the spaces, tabs and
line breaks around it (the characters `trim` takes away, §7.23.8), is an
optional `-` and one or more decimal digits, and the number is within the
range of `Int`; `toInt(text)` is that number. This file defines both on the
characters of a text, as the runtime (`parse_int` after `text_trim`) and
the compiler (`run::to_int`) compute them, and proves what the prover and
the rest of the language rely on:

1. `readInt_range`: a number read is within the range of `Int`, so `toInt`
   never overflows;
2. `readInt_trim`: the blanks around a text do not change what it says
   (the runtime trims first, `isInt(" 7 ")` is `isInt("7")`);
3. `readInt_decimal`: every `Int` written in decimal
   is read back as itself, so `isInt` is true of it (no number is lost);
4. `readInt_digits`: what a text says is made of its digits only, so two
   texts with the same sign and digits (leading zeros aside) say the same.

TRUSTED DEFINITIONS: `minInt`, `maxInt`, `digitValue`, `digitsValue`,
`readInt` (they are SPEC.md §7.27.2 itself).
-/

namespace Entia.Text

/-- The ends of the range of `Int`: 64-bit signed. -/
def minInt : Int := -9223372036854775808
def maxInt : Int := 9223372036854775807

/-- The value of a decimal digit. -/
def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- The number that decimal digits say, the first the most significant. -/
def digitsValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + digitValue c) 0

/-- What decimal digits say, if the text is one or more of them. -/
def unsigned (ds : List Char) : Option Nat :=
  if ds ≠ [] ∧ ds.all Char.isDigit = true then some (digitsValue ds) else none

/-- What an optional `-` and digits say. -/
def signed : List Char → Option Int
  | [] => none
  | c :: ds => if c = '-' then (unsigned ds).map (fun n => -(n : Int))
    else (unsigned (c :: ds)).map (fun n => (n : Int))

/-- Within the range of `Int`. -/
def inRange (n : Int) : Bool := decide (minInt ≤ n ∧ n ≤ maxInt)

/-- What a text says as an `Int`, if it says one (SPEC.md §7.27.2). -/
def readInt (s : List Char) : Option Int :=
  (signed (trim s)).filter inRange

/-- `isInt(text)`. -/
def isInt (s : List Char) : Bool := (readInt s).isSome

/-- `toInt(text)`, where `isInt(text)` is true (its `requires`); 0 where it
is not, which no accepted program reaches. -/
def toInt (s : List Char) : Int := (readInt s).getD 0

/-! ## What is proved -/

/-- 1. A number read is within the range of `Int`. -/
theorem readInt_range (s : List Char) (n : Int) (h : readInt s = some n) :
    minInt ≤ n ∧ n ≤ maxInt := by
  unfold readInt at h
  cases hs : signed (trim s) with
  | none => simp [hs] at h
  | some m =>
    simp only [hs, Option.filter] at h
    split at h
    · rename_i hr; cases h; simpa [inRange] using hr
    · cases h

/-- `toInt` gives what `isInt` found. -/
theorem toInt_of_isInt (s : List Char) (h : isInt s = true) : readInt s = some (toInt s) := by
  unfold isInt at h
  unfold toInt
  cases hr : readInt s with
  | none => simp [hr] at h
  | some n => rfl

/-- `toInt` of a text that `isInt` holds of is within the range of `Int`. -/
theorem toInt_range (s : List Char) (h : isInt s = true) :
    minInt ≤ toInt s ∧ toInt s ≤ maxInt :=
  readInt_range s _ (toInt_of_isInt s h)

/-- 2. The blanks around a text do not change what it says. -/
theorem readInt_trim (s : List Char) : readInt (trim s) = readInt s := by
  unfold readInt
  rw [trim_trim]

theorem isInt_trim (s : List Char) : isInt (trim s) = isInt s := by
  simp [isInt, readInt_trim]

/-- A digit is not `-`. -/
theorem digit_ne_minus (c : Char) (h : c.isDigit = true) : c ≠ '-' := by
  intro he; subst he; revert h; decide

/-- 4. What a text says depends on its sign and digits only: a text that
is, blanks around it aside, digits says their number, and one that is `-`
and digits says minus their number, within the range of `Int`. -/
theorem readInt_digits (s ds : List Char) (hs : trim s = ds)
    (hd : ds ≠ []) (hall : ds.all Char.isDigit = true) (hr : (digitsValue ds : Int) ≤ maxInt) :
    readInt s = some (digitsValue ds : Int) := by
  unfold readInt
  rw [hs]
  cases ds with
  | nil => exact absurd rfl hd
  | cons c rest =>
    have hc : c.isDigit = true := by simp [List.all_cons] at hall; exact hall.1
    have h0 : minInt ≤ (digitsValue (c :: rest) : Int) := by unfold minInt; omega
    simp [signed, digit_ne_minus c hc, unsigned, hall, Option.filter, inRange, h0, hr]

theorem readInt_minus_digits (s ds : List Char) (hs : trim s = '-' :: ds)
    (hd : ds ≠ []) (hall : ds.all Char.isDigit = true)
    (hr : minInt ≤ -(digitsValue ds : Int)) :
    readInt s = some (-(digitsValue ds : Int)) := by
  unfold readInt
  rw [hs]
  have h1 : -(digitsValue ds : Int) ≤ maxInt := by unfold maxInt; omega
  simp [signed, unsigned, hd, hall, Option.filter, inRange, hr, h1]

/-! ### 3. Every `Int` is read back from its decimal text -/

/-- The digits `Nat.toDigits` writes are decimal digits. -/
theorem toDigitsCore_isDigit (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, c.isDigit = true ∧ c.toNat - '0'.toNat < 10) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, c.isDigit = true ∧ c.toNat - '0'.toNat < 10 := by
  induction fuel generalizing n acc with
  | zero => simpa [Nat.toDigitsCore] using hacc
  | succ fuel ih =>
    simp only [Nat.toDigitsCore]
    have hd : (Nat.digitChar (n % 10)).isDigit = true ∧
        (Nat.digitChar (n % 10)).toNat - '0'.toNat < 10 := by
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by decide)
      generalize n % 10 = k at hlt
      match k, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide
    split
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd
      · exact hacc c hc
    · apply ih
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd
      · exact hacc c hc

theorem digitValue_digitChar (k : Nat) (hk : k < 10) : digitValue (Nat.digitChar k) = k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

theorem digitsValue_append (ds : List Char) (c : Char) :
    digitsValue (ds ++ [c]) = digitsValue ds * 10 + digitValue c := by
  simp [digitsValue, List.foldl_append]

/-- The digits `Nat.toDigitsCore` puts before `acc` say `n` followed by
`acc`, when the fuel is enough. -/
theorem digitsValue_toDigitsCore (fuel n : Nat) (acc : List Char) (hf : n < fuel) :
    ∃ k, Nat.toDigitsCore 10 fuel n acc = k ++ acc ∧ digitsValue k = n ∧ k ≠ [] := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    simp only [Nat.toDigitsCore]
    have hlt : n % 10 < 10 := Nat.mod_lt _ (by decide)
    split
    · rename_i hq
      refine ⟨[Nat.digitChar (n % 10)], rfl, ?_, by simp⟩
      have : n < 10 := by
        have := Nat.div_add_mod n 10
        omega
      rw [Nat.mod_eq_of_lt this]
      simp [digitsValue, digitValue_digitChar n this]
    · rename_i hq
      have hfuel : n / 10 < fuel := by omega
      obtain ⟨k, hk, hv, hne⟩ := ih (n / 10) (Nat.digitChar (n % 10) :: acc) hfuel
      refine ⟨k ++ [Nat.digitChar (n % 10)], by simp [hk], ?_, by simp⟩
      rw [digitsValue_append, hv, digitValue_digitChar _ hlt]
      exact Nat.div_add_mod' n 10 ▸ by omega

theorem digitsValue_toDigits (n : Nat) :
    digitsValue (Nat.toDigits 10 n) = n ∧ Nat.toDigits 10 n ≠ [] ∧
      (Nat.toDigits 10 n).all Char.isDigit = true := by
  obtain ⟨k, hk, hv, hne⟩ := digitsValue_toDigitsCore (n + 1) n [] (by omega)
  have hdig := toDigitsCore_isDigit (n + 1) n [] (by simp)
  unfold Nat.toDigits
  rw [hk] at hdig ⊢
  simp only [List.append_nil] at hdig ⊢
  refine ⟨hv, hne, ?_⟩
  simp only [List.all_eq_true]
  intro c hc
  exact (hdig c hc).1

/-- Nothing that `trim` takes away is a digit or `-`. -/
theorem blank_false_of_digit (c : Char) (h : c.isDigit = true ∨ c = '-') : blank c = false := by
  unfold blank
  rcases h with h | rfl
  · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> subst he <;> revert h <;> decide
  · decide

/-- A text whose first and last characters are not blank is its own trim. -/
theorem trim_of_ends (s : List Char) (hh : ∀ c, s.head? = some c → blank c = false)
    (hl : ∀ c, s.getLast? = some c → blank c = false) : trim s = s := by
  unfold trim dropEnd
  rw [dropWhile_of_head s hh]
  have : s.reverse.dropWhile blank = s.reverse := by
    apply dropWhile_of_head
    intro c hc
    apply hl
    simpa [List.head?_reverse] using hc
  rw [this, List.reverse_reverse]

/-- The digits of a number, as `Nat.toDigits` writes them, are their own
trim, also after a `-`. -/
theorem trim_toDigits (pre : List Char) (hpre : pre = [] ∨ pre = ['-']) (m : Nat) :
    trim (pre ++ Nat.toDigits 10 m) = pre ++ Nat.toDigits 10 m := by
  obtain ⟨_, hne, hall⟩ := digitsValue_toDigits m
  have hdig : ∀ c ∈ Nat.toDigits 10 m, c.isDigit = true := by
    simpa [List.all_eq_true] using hall
  apply trim_of_ends
  · intro c hc
    rcases hpre with rfl | rfl
    · apply blank_false_of_digit; left
      exact hdig c (List.mem_of_head? (by simpa using hc))
    · simp at hc
      subst hc
      decide
  · intro c hc
    apply blank_false_of_digit; left
    rw [List.getLast?_append] at hc
    cases hl : (Nat.toDigits 10 m).getLast? with
    | none => simp [List.getLast?_eq_none_iff] at hl; exact absurd hl hne
    | some d =>
      simp [hl] at hc
      subst hc
      exact hdig d (List.mem_of_getLast? hl)

/-- An `Int` written in decimal: `-` below zero, then the digits of its
magnitude (`toString` writes the same; Lean's `String` append is opaque to
proofs, so the characters are given here). -/
def decimal (n : Int) : List Char :=
  if n < 0 then '-' :: Nat.toDigits 10 n.natAbs else Nat.toDigits 10 n.natAbs

/-- 3. Every `Int` written in decimal is read back as itself. -/
theorem readInt_decimal (n : Int) (hlo : minInt ≤ n) (hhi : n ≤ maxInt) :
    readInt (decimal n) = some n := by
  obtain ⟨hv, hne, hall⟩ := digitsValue_toDigits n.natAbs
  unfold decimal
  split
  · rename_i hn
    have := readInt_minus_digits ('-' :: Nat.toDigits 10 n.natAbs) (Nat.toDigits 10 n.natAbs)
      (by simpa using trim_toDigits ['-'] (Or.inr rfl) n.natAbs) hne hall
      (by rw [hv]; unfold minInt maxInt at *; omega)
    rw [this, hv]
    congr 1
    omega
  · rename_i hn
    have := readInt_digits (Nat.toDigits 10 n.natAbs) (Nat.toDigits 10 n.natAbs)
      (by simpa using trim_toDigits [] (Or.inl rfl) n.natAbs) hne hall
      (by rw [hv]; unfold minInt maxInt at *; omega)
    rw [this, hv]
    congr 1
    exact Int.natAbs_of_nonneg (by omega)

/-- So `isInt` is true of every `Int` written in decimal, and `toInt` gives
it back. -/
theorem toInt_decimal (n : Int) (hlo : minInt ≤ n) (hhi : n ≤ maxInt) :
    isInt (decimal n) = true ∧ toInt (decimal n) = n := by
  simp [isInt, toInt, readInt_decimal n hlo hhi]

end Entia.Text
