/-!
# The order of texts, dates and instants (SPEC §7.17.7)

`before` is what `<` on two `String`s or two `Date`s says: the first
character that differs decides, by its code point, and a text is after
every text it begins with. Two `Instant`s are compared the same way
without the `Z` they both end in (`instantBefore`).

The prover gives each text a place, a number, and reads `a < b` as "the
place of `a` is less". `texts_in_places` and `instants_in_places` say that
there are such places: the order is kept, and no two texts share one.

TRUSTED DEFINITIONS: `before`, `instantBefore` (they are SPEC §7.17.7 itself).
-/

namespace Entia.Text

/-- `a` comes before `b`, by the code points of the characters. -/
def before : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => a.toNat < b.toNat || (a == b && before as bs)

/-- The instant `a` is before `b`: compared without the `Z` at the end. -/
def instantBefore (a b : List Char) : Bool := before a.dropLast b.dropLast

/-- What each further character counts for. -/
def share : Rat := 1 / 1114114

theorem share_pos : 0 < share := by decide +kernel
theorem share_whole : share * 1114114 = 1 := by decide +kernel

/-- The place of a text: its characters as the digits after the point. -/
def place : List Char → Rat
  | [] => 0
  | c :: cs => ((c.toNat + 1 : Nat) + place cs) * share

theorem toNat_small (c : Char) : c.toNat + 1 ≤ 1114112 := by
  have h := c.valid
  simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at *
  omega

theorem place_range (s : List Char) : 0 ≤ place s ∧ place s < 1 := by
  induction s with
  | nil => simp only [place]; decide +kernel
  | cons c cs ih =>
    have hs := share_pos
    have hw := share_whole
    have hc : ((c.toNat + 1 : Nat) : Rat) ≤ (1114112 : Nat) := Rat.natCast_le_natCast.mpr (toNat_small c)
    have h0 : (0 : Rat) ≤ ((c.toNat + 1 : Nat) : Rat) := Rat.natCast_nonneg
    simp only [place]
    constructor
    · exact Rat.mul_nonneg (by grind) (by grind)
    · have : ((c.toNat + 1 : Nat) + place cs) * share < 1114114 * share :=
        Rat.mul_lt_mul_of_pos_right (by grind) hs
      grind

theorem place_before (a b : List Char) (h : before a b = true) : place a < place b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [before] at h
    | cons d ds =>
      have h0 := (place_range ds).1
      have h1 : (0 : Rat) ≤ (d.toNat : Rat) := Rat.natCast_nonneg
      simp only [place]
      refine Rat.mul_pos ?_ share_pos
      grind
  | cons c cs ih =>
    cases b with
    | nil => simp [before] at h
    | cons d ds =>
      simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
      simp only [place]
      refine Rat.mul_lt_mul_of_pos_right ?_ share_pos
      rcases h with h | ⟨h, ht⟩
      · have hc := (place_range cs).2
        have hd := (place_range ds).1
        have : ((c.toNat + 1 + 1 : Nat) : Rat) ≤ ((d.toNat + 1 : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega)
        grind
      · subst h
        have := ih ds ht
        grind

/-- Of two texts one is before the other, or they are the same. -/
theorem before_total (a b : List Char) : before a b = true ∨ a = b ∨ before b a = true := by
  induction a generalizing b with
  | nil => cases b <;> simp [before]
  | cons c cs ih =>
    cases b with
    | nil => simp [before]
    | cons d ds =>
      simp only [before, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rcases Nat.lt_trichotomy c.toNat d.toNat with h | h | h
      · exact .inl (.inl h)
      · have hcd : c = d := Char.ext (UInt32.toNat_inj.mp h)
        subst hcd
        rcases ih ds with h | h | h
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr (.inl (by rw [h]))
        · exact .inr (.inr (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inl h))

theorem before_iff (a b : List Char) : before a b = true ↔ place a < place b := by
  refine ⟨place_before a b, fun h => ?_⟩
  rcases before_total a b with t | t | t
  · exact t
  · subst t; exact absurd h (Rat.lt_irrefl)
  · have := place_before b a t; grind

theorem place_inj (a b : List Char) (h : place a = place b) : a = b := by
  rcases before_total a b with t | t | t
  · have := place_before a b t; grind
  · exact t
  · have := place_before b a t; grind

/-- What gives each text a place of its own can be read back. -/
theorem read_back (f : List Char → Rat) (inj : ∀ a b, f a = f b → a = b) :
    ∃ back : Rat → List Char, ∀ t, back (f t) = t := by
  classical
  refine ⟨fun r => if h : ∃ t, f t = r then h.choose else [], fun t => ?_⟩
  have h : ∃ u, f u = f t := ⟨t, rfl⟩
  simp only [h, dif_pos]
  exact inj _ _ h.choose_spec

/-- The texts are in one order, each at a place of its own: the prover's
fact on `<` for `String` and `Date`. -/
theorem texts_in_places : ∃ (place : List Char → Rat) (back : Rat → List Char),
    (∀ t, back (place t) = t) ∧ ∀ a b, before a b = true ↔ place a < place b := by
  obtain ⟨back, h⟩ := read_back place place_inj
  exact ⟨place, back, h, before_iff⟩

/-- The place of an instant; a text that is none has one below them all. -/
def instantPlace (t : List Char) : Rat :=
  if t.getLast? = some 'Z' then place t.dropLast else - place t - 1

theorem instantPlace_inj (a b : List Char) (h : instantPlace a = instantPlace b) : a = b := by
  have ha := place_range a
  have hb := place_range b
  have ha' := place_range a.dropLast
  have hb' := place_range b.dropLast
  simp only [instantPlace] at h
  split at h <;> split at h
  · rename_i za zb
    have hd := place_inj _ _ h
    obtain ⟨as, rfl⟩ := List.getLast?_eq_some_iff.mp za
    obtain ⟨bs, rfl⟩ := List.getLast?_eq_some_iff.mp zb
    simp only [List.dropLast_concat] at hd
    rw [hd]
  · grind
  · grind
  · exact place_inj _ _ (by grind)

/-- The instants, which all end in `Z`, are in one order, each at a place
of its own: the prover's fact on `<` for `Instant`. -/
theorem instants_in_places : ∃ (place : List Char → Rat) (back : Rat → List Char),
    (∀ t, back (place t) = t) ∧
    ∀ a b, a.getLast? = some 'Z' → b.getLast? = some 'Z' →
      (instantBefore a b = true ↔ place a < place b) := by
  obtain ⟨back, h⟩ := read_back instantPlace instantPlace_inj
  refine ⟨instantPlace, back, h, fun a b ha hb => ?_⟩
  simp only [instantPlace, ha, hb, if_pos, instantBefore]
  exact before_iff _ _

end Entia.Text
