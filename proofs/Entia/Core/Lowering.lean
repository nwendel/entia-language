import Entia.Core.Tags
import Entia.Core.OwnedLines

/-!
# The lowering is the counted semantics for whole actions (SPEC.md §11.2)

Proofs of the E5/W1b obligations: `lower_wf`, `lower_init`, `lower_expr`,
`lower_steps`. Nothing here is trusted: the statements only mention the
definitions of `Lines.lean` and `Tags.lean`.
-/

namespace Entia.Core

/-! ## Mixed-radix numbers -/

theorem foldl_mul_init (l : List Nat) (a : Nat) : l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (1 * x)]; simp [Nat.mul_assoc]

theorem product_nil : product [] = 1 := rfl

theorem product_cons (a : Nat) (l : List Nat) : product (a :: l) = a * product l := by
  simp only [product, List.foldl_cons]; rw [foldl_mul_init]; simp

theorem product_pos : ∀ (l : List Nat), (∀ n ∈ l, 0 < n) → 0 < product l
  | [], _ => by simp [product]
  | a :: l, h => by
    rw [product_cons]
    exact Nat.mul_pos (h a (by simp)) (product_pos l fun n hn => h n (by simp [hn]))

/-- The value of a tuple of states in the radices `sizes`. -/
def radix : List Nat → List Nat → Nat
  | n :: ns, x :: xs => x * product ns + radix ns xs
  | _, _ => 0

def wt (sizes : List Nat) (d : Nat) : Nat := product (sizes.drop (d + 1))

theorem weight_eq (L : ListLayout) (d : Nat) : L.weight d = wt L.sizes d := rfl

theorem wt_zero (n : Nat) (ns : List Nat) : wt (n :: ns) 0 = product ns := by simp [wt]

theorem wt_succ (n : Nat) (ns : List Nat) (d : Nat) : wt (n :: ns) (d + 1) = wt ns d := by
  simp [wt]

/-- Pointwise bound, lengths equal. -/
def Below : List Nat → List Nat → Prop
  | [], [] => True
  | n :: ns, x :: xs => x < n ∧ Below ns xs
  | _, _ => False

theorem below_of_within : ∀ (sizes x : List Nat), Within sizes x → Below sizes x
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Within] at h
  | _ :: _, [], h => by simp [Within] at h
  | n :: ns, x :: xs, h => by
    obtain ⟨hl, hb⟩ := h
    refine ⟨by simpa using hb 0 (by simp) (by simp), below_of_within ns xs ⟨by simpa using hl, ?_⟩⟩
    intro d h1 h2
    simpa using hb (d + 1) (by simp; omega) (by simp; omega)

theorem within_of_below : ∀ (sizes x : List Nat), Below sizes x → Within sizes x
  | [], [], _ => ⟨rfl, by intro d h; simp at h⟩
  | [], _ :: _, h => by simp [Below] at h
  | _ :: _, [], h => by simp [Below] at h
  | n :: ns, x :: xs, h => by
    obtain ⟨h0, hr⟩ := h
    obtain ⟨hl, hb⟩ := within_of_below ns xs hr
    refine ⟨by simp [hl], ?_⟩
    intro d h1 h2
    cases d with
    | zero => simpa using h0
    | succ d => simpa using hb d (by simpa using h1) (by simpa using h2)

theorem below_length : ∀ (sizes x : List Nat), Below sizes x → x.length = sizes.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Below] at h
  | _ :: _, [], h => by simp [Below] at h
  | _ :: ns, _ :: xs, h => by simp [below_length ns xs h.2]

theorem radix_lt : ∀ (sizes x : List Nat), Below sizes x → radix sizes x < product sizes
  | [], [], _ => by simp [radix, product]
  | [], _ :: _, h => by simp [Below] at h
  | _ :: _, [], h => by simp [Below] at h
  | n :: ns, x :: xs, h => by
    obtain ⟨h0, hr⟩ := h
    have ih := radix_lt ns xs hr
    rw [product_cons, radix]
    calc x * product ns + radix ns xs < x * product ns + product ns := by omega
      _ = (x + 1) * product ns := by rw [Nat.add_mul]; simp
      _ ≤ n * product ns := Nat.mul_le_mul_right _ h0

theorem foldl_add_init' (l : List Nat) (a : Nat) : l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (0 + x)]; omega

/-- The tag number as a sum over `range`. -/
theorem foldl_add_init (l : List Nat) (f : Nat → Nat) (a : Nat) :
    l.foldl (fun acc d => acc + f d) a = a + l.foldl (fun acc d => acc + f d) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (0 + f x)]; omega

theorem foldl_range_succ (n : Nat) (f : Nat → Nat) :
    (List.range (n + 1)).foldl (fun acc d => acc + f d) 0 =
      f 0 + (List.range n).foldl (fun acc d => acc + f (d + 1)) 0 := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, foldl_add_init]
  simp

theorem tagOf_eq : ∀ (sizes x : List Nat) (base : Nat) (st : List Nat), x.length = sizes.length →
    (ListLayout.mk base sizes st).tagOf x = radix sizes x
  | [], [], _, _, _ => by simp [ListLayout.tagOf, radix]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | n :: ns, x :: xs, base, st, h => by
    have ih := tagOf_eq ns xs base st (by simpa using h)
    simp only [ListLayout.tagOf, List.length_cons] at ih ⊢
    rw [foldl_range_succ, radix]
    simp only [List.getD_cons_zero, List.getD_cons_succ, weight_eq, wt_zero, wt_succ] at ih ⊢
    rw [ih]

theorem product_split : ∀ (ns : List Nat) (d : Nat) (h : d < ns.length),
    product ns = product (ns.take d) * (ns[d] * wt ns d)
  | [], _, h => by simp at h
  | n :: ns, 0, _ => by simp [product_nil, product_cons, wt_zero]
  | n :: ns, d + 1, h => by
    have ih := product_split ns d (by simpa using h)
    simp only [List.take_succ_cons, product_cons, List.getElem_cons_succ, wt_succ]
    rw [ih, Nat.mul_assoc]

theorem radix_digit : ∀ (sizes x : List Nat) (d : Nat) (h : d < sizes.length), Below sizes x →
    (radix sizes x / wt sizes d) % sizes[d] = x.getD d 0
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, hb => by simp [Below] at hb
  | n :: ns, x :: xs, 0, _, hb => by
    obtain ⟨h0, hr⟩ := hb
    have hlt := radix_lt ns xs hr
    have hpos : 0 < product ns := by omega
    simp only [radix, wt_zero, List.getElem_cons_zero, List.getD_cons_zero]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]
    simp [Nat.mod_eq_of_lt h0]
  | n :: ns, x :: xs, d + 1, h, hb => by
    obtain ⟨h0, hr⟩ := hb
    have hd : d < ns.length := by simpa using h
    have ih := radix_digit ns xs d hd hr
    have hlt := radix_lt ns xs hr
    simp only [radix, wt_succ, List.getElem_cons_succ, List.getD_cons_succ]
    rw [← ih, product_split ns d hd]
    have hw : 0 < wt ns d := by
      rcases Nat.eq_zero_or_pos (wt ns d) with h | h
      · rw [product_split ns d hd, h] at hlt; simp at hlt
      · exact h
    have : x * (product (ns.take d) * (ns[d] * wt ns d)) =
        (x * product (ns.take d) * ns[d]) * wt ns d := by
      simp [Nat.mul_assoc]
    rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.add_mul_mod_self_right]

theorem radix_set : ∀ (sizes x : List Nat) (d v : Nat), d < sizes.length →
    x.length = sizes.length →
    radix sizes (x.set d v) + x.getD d 0 * wt sizes d = radix sizes x + v * wt sizes d
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | n :: ns, x :: xs, 0, v, _, _ => by
    simp only [List.set_cons_zero, radix, wt_zero, List.getD_cons_zero]; omega
  | n :: ns, x :: xs, d + 1, v, h, hl => by
    have ih := radix_set ns xs d v (by simpa using h) (by simpa using hl)
    simp only [List.set_cons_succ, radix, wt_succ, List.getD_cons_succ]; omega

theorem below_set : ∀ (sizes x : List Nat) (d v : Nat) (h : d < sizes.length), Below sizes x →
    v < sizes[d] → Below sizes (x.set d v)
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, hb, _ => by simp [Below] at hb
  | n :: ns, x :: xs, 0, v, _, hb, hv => ⟨by simpa using hv, hb.2⟩
  | n :: ns, x :: xs, d + 1, v, h, hb, hv =>
    ⟨hb.1, below_set ns xs d v (by simpa using h) hb.2 (by simpa using hv)⟩

/-- Every tag is the number of a tuple of states. -/
theorem radix_surj : ∀ (sizes : List Nat) (tag : Nat), tag < product sizes →
    ∃ x, Below sizes x ∧ radix sizes x = tag
  | [], tag, h => ⟨[], trivial, by simp [product] at h; simp [radix, h]⟩
  | n :: ns, tag, h => by
    rw [product_cons] at h
    have hpos : 0 < product ns := by
      rcases Nat.eq_zero_or_pos (product ns) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    obtain ⟨xs, hb, hx⟩ := radix_surj ns (tag % product ns) (Nat.mod_lt _ hpos)
    refine ⟨tag / product ns :: xs, ⟨?_, hb⟩, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hpos).2 h
    · simp only [radix, hx]; rw [Nat.mul_comm]; exact Nat.div_add_mod tag (product ns)

/-! ## Tags of one owned list -/

theorem tagOf_radix (L : ListLayout) (x : List Nat) (h : Within L.sizes x) :
    L.tagOf x = radix L.sizes x := by
  cases L with | mk base sizes st => exact tagOf_eq sizes x base st h.1

theorem tagOf_lt (L : ListLayout) (x : List Nat) (h : Within L.sizes x) : L.tagOf x < L.tags := by
  rw [tagOf_radix L x h]; exact radix_lt _ _ (below_of_within _ _ h)

theorem digit_tagOf (L : ListLayout) (x : List Nat) (h : Within L.sizes x) (d : Nat)
    (hd : d < L.sizes.length) (hpos : ∀ n ∈ L.sizes, 0 < n) :
    L.digit (L.tagOf x) d = x.getD d 0 := by
  have hp : L.sizes[d] > 0 := hpos _ (List.getElem_mem hd)
  simp only [ListLayout.digit, List.getElem?_eq_getElem hd, hp, if_true, weight_eq]
  rw [tagOf_radix L x h]
  exact radix_digit _ _ d hd (below_of_within _ _ h)

theorem within_set (sizes x : List Nat) (d v : Nat) (hd : d < sizes.length) (h : Within sizes x)
    (hv : v < sizes[d]) : Within sizes (x.set d v) :=
  within_of_below _ _ (below_set _ _ d v hd (below_of_within _ _ h) hv)

theorem withDigit_tagOf (L : ListLayout) (x : List Nat) (h : Within L.sizes x) (d v : Nat)
    (hd : d < L.sizes.length) (hpos : ∀ n ∈ L.sizes, 0 < n) (hv : v < L.sizes[d]) :
    L.withDigit (L.tagOf x) d v = L.tagOf (x.set d v) := by
  have hdig := digit_tagOf L x h d hd hpos
  have hset := radix_set L.sizes x d v hd h.1
  rw [tagOf_radix L _ (within_set _ _ d v hd h hv)]
  simp only [ListLayout.withDigit, show ¬ (d ≥ L.sizes.length) by omega, if_false, hdig, weight_eq]
  rw [tagOf_radix L x h]
  have hge := radix_set L.sizes x d 0 hd h.1
  omega

theorem tag_decode (L : ListLayout) (tag : Nat) (h : tag < L.tags) :
    ∃ x, Within L.sizes x ∧ L.tagOf x = tag := by
  obtain ⟨x, hb, hx⟩ := radix_surj L.sizes tag h
  have hw := within_of_below _ _ hb
  exact ⟨x, hw, by rw [tagOf_radix L x hw, hx]⟩

theorem within_getD (sizes x : List Nat) (h : Within sizes x) (d : Nat) (hd : d < sizes.length) :
    x.getD d 0 < sizes[d] := by
  have hx : d < x.length := by rw [h.1]; exact hd
  have := h.2 d hx hd
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx] using this

theorem digit_lt (L : ListLayout) (tag d : Nat) (h : tag < L.tags) (hd : d < L.sizes.length)
    (hpos : ∀ n ∈ L.sizes, 0 < n) : L.digit tag d < L.sizes[d] := by
  obtain ⟨x, hw, rfl⟩ := tag_decode L tag h
  rw [digit_tagOf L x hw d hd hpos]
  exact within_getD _ _ hw d hd

theorem withDigit_lt (L : ListLayout) (tag d v : Nat) (h : tag < L.tags)
    (hpos : ∀ n ∈ L.sizes, 0 < n) (hv : ∀ hd : d < L.sizes.length, v < L.sizes[d]) :
    L.withDigit tag d v < L.tags := by
  by_cases hd : d < L.sizes.length
  · obtain ⟨x, hw, rfl⟩ := tag_decode L tag h
    rw [withDigit_tagOf L x hw d v hd hpos (hv hd)]
    exact tagOf_lt L _ (within_set _ _ d v hd hw (hv hd))
  · simp only [ListLayout.withDigit, show d ≥ L.sizes.length by omega, if_true]; exact h

/-! ## The abstract state, block by block -/

/-- The capped counts of one owned list, one per tag. -/
def block (L : ListLayout) (xs : List (List Nat)) : List Nat :=
  (List.range L.tags).map fun tag => min 2 (xs.countP fun states => L.tagOf states == tag)

theorem block_length (L : ListLayout) (xs : List (List Nat)) : (block L xs).length = L.tags := by
  simp [block]

/-- Blocks laid one after the other; `g i L` is the block of list `i`. -/
def assemble (lays : List ListLayout) (k : Nat) (g : Nat → ListLayout → List Nat) : List Nat :=
  (lays.zipIdx k).flatMap fun (L, i) => g i L

theorem alpha_eq (e : LAggregate) (t : TState) :
    t.alpha e = t.tags ++ assemble e.layout 0 (fun i L => block L (t.lists i)) := rfl

theorem assemble_cons (L : ListLayout) (lays : List ListLayout) (k : Nat)
    (g : Nat → ListLayout → List Nat) :
    assemble (L :: lays) k g = g k L ++ assemble lays (k + 1) g := by
  simp [assemble, List.zipIdx_cons]

theorem assemble_congr : ∀ (lays : List ListLayout) (k : Nat) (g g' : Nat → ListLayout → List Nat),
    (∀ l L, lays[l]? = some L → g (k + l) L = g' (k + l) L) →
    assemble lays k g = assemble lays k g'
  | [], _, _, _, _ => rfl
  | L :: lays, k, g, g', h => by
    have h0 := h 0 L rfl
    rw [Nat.add_zero] at h0
    rw [assemble_cons, assemble_cons, h0]
    rw [assemble_congr lays (k + 1) g g' fun l L' hl => by
      have := h (l + 1) L' (by simpa using hl)
      rwa [show k + (l + 1) = k + 1 + l by omega] at this]

theorem mkLayout_base (base : Nat) (sizes : List Nat) (starts : List (List Nat)) :
    (mkLayout base sizes starts).base = base := rfl

theorem assemble_get : ∀ (lists : List (List Nat)) (ss : List (List (List Nat))) (base k : Nat)
    (pre : List Nat)
    (g : Nat → ListLayout → List Nat) (l : Nat) (L : ListLayout) (tag : Nat),
    pre.length = base → (∀ i L', (g i L').length = L'.tags) →
    (layoutFrom base lists ss)[l]? = some L → tag < L.tags →
    (pre ++ assemble (layoutFrom base lists ss) k g).getD (L.base + tag) 0 = (g (k + l) L).getD tag 0
  | [], _, _, _, _, _, l, _, _, _, _, h, _ => by simp [layoutFrom] at h
  | s :: rest, ss, base, k, pre, g, 0, L, tag, hp, hg, h, ht => by
    simp only [layoutFrom, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [layoutFrom, assemble_cons]
    have hlen := hg k (mkLayout base s (ss.headD []))
    generalize ss.headD [] = st at hlen ht ⊢
    simp only [List.getD_eq_getElem?_getD, Nat.add_zero]
    simp only [mkLayout_base]
    rw [List.getElem?_append_right (by simp [hp]), List.getElem?_append_left (by simp [hp]; omega)]
    simp [hp]
  | s :: rest, ss, base, k, pre, g, l + 1, L, tag, hp, hg, h, ht => by
    simp only [layoutFrom, List.getElem?_cons_succ] at h
    simp only [layoutFrom, assemble_cons]
    rw [← List.append_assoc]
    have := assemble_get rest ss.tail (base + product s) (k + 1)
      (pre ++ g k (mkLayout base s (ss.headD []))) g l L tag
      (by simp [hp, hg, ListLayout.tags, mkLayout]) hg h ht
    rw [this, show k + 1 + l = k + (l + 1) by omega]

theorem assemble_set : ∀ (lists : List (List Nat)) (ss : List (List (List Nat))) (base k : Nat)
    (pre : List Nat)
    (g : Nat → ListLayout → List Nat) (l : Nat) (L : ListLayout) (tag v : Nat),
    pre.length = base → (∀ i L', (g i L').length = L'.tags) →
    (layoutFrom base lists ss)[l]? = some L → tag < L.tags →
    (pre ++ assemble (layoutFrom base lists ss) k g).set (L.base + tag) v =
      pre ++ assemble (layoutFrom base lists ss) k
        (fun i L' => if i = k + l then (g i L').set tag v else g i L')
  | [], _, _, _, _, _, l, _, _, _, _, _, h, _ => by simp [layoutFrom] at h
  | s :: rest, ss, base, k, pre, g, 0, L, tag, v, hp, hg, h, ht => by
    simp only [layoutFrom, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [layoutFrom, assemble_cons, Nat.add_zero, if_true]
    have hlen := hg k (mkLayout base s (ss.headD []))
    generalize ss.headD [] = st at hlen ht ⊢
    simp only [mkLayout_base]
    rw [List.set_append_right _ _ (by simp [hp]), List.set_append_left _ _ (by simp [hp]; omega)]
    congr 2
    · simp [hp]
    · exact assemble_congr _ _ _ _ fun l L' _ => by
        simp [show ¬ (k + 1 + l = k) by omega]
  | s :: rest, ss, base, k, pre, g, l + 1, L, tag, v, hp, hg, h, ht => by
    simp only [layoutFrom, List.getElem?_cons_succ] at h
    simp only [layoutFrom, assemble_cons]
    rw [← List.append_assoc]
    have := assemble_set rest ss.tail (base + product s) (k + 1)
      (pre ++ g k (mkLayout base s (ss.headD []))) g l L tag v
      (by simp [hp, hg, ListLayout.tags, mkLayout]) hg h ht
    rw [this, List.append_assoc, show k + 1 + l = k + (l + 1) by omega]
    simp

theorem assemble_length : ∀ (lays : List ListLayout) (k : Nat) (g : Nat → ListLayout → List Nat),
    (∀ i L', (g i L').length = L'.tags) →
    (assemble lays k g).length = (lays.map (·.tags)).foldl (· + ·) 0
  | [], _, _, _ => rfl
  | L :: lays, k, g, hg => by
    rw [assemble_cons, List.length_append, hg, assemble_length lays (k + 1) g hg]
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_add_init' _ (0 + L.tags)]; omega

/-! ## Reading the abstract state -/

theorem layoutFrom_sizes : ∀ (lists : List (List Nat)) (ss : List (List (List Nat)))
    (base l : Nat) (L : ListLayout),
    (layoutFrom base lists ss)[l]? = some L → lists[l]? = some L.sizes
  | [], _, _, _, _, h => by simp [layoutFrom] at h
  | s :: rest, ss, base, 0, L, h => by
    simp only [layoutFrom, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | s :: rest, ss, base, l + 1, L, h => by
    simp only [layoutFrom, List.getElem?_cons_succ] at h
    simpa using layoutFrom_sizes rest ss.tail _ l L h

theorem layoutFrom_length : ∀ (lists : List (List Nat)) (ss : List (List (List Nat))) (base : Nat),
    (layoutFrom base lists ss).length = lists.length
  | [], _, _ => rfl
  | _ :: rest, ss, base => by simp [layoutFrom, layoutFrom_length rest]

/-- The start tags of an owned list are the tags of its start lines. -/
theorem layoutFrom_starts : ∀ (lists : List (List Nat)) (ss : List (List (List Nat)))
    (base l : Nat) (L : ListLayout),
    (layoutFrom base lists ss)[l]? = some L →
      L.starts = (tuples (ss.getD l [])).map L.tagOf
  | [], _, _, _, _, h => by simp [layoutFrom] at h
  | s :: rest, ss, base, 0, L, h => by
    simp only [layoutFrom, List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    cases ss <;> rfl
  | s :: rest, ss, base, l + 1, L, h => by
    simp only [layoutFrom, List.getElem?_cons_succ] at h
    rw [layoutFrom_starts rest ss.tail _ l L h]
    cases ss <;> simp

theorem layout_sizes (e : LAggregate) (l : Nat) (L : ListLayout) (h : e.layout[l]? = some L) :
    e.lists[l]? = some L.sizes := layoutFrom_sizes _ _ _ l L h

/-- A start line of an owned list has a start tag. -/
theorem starts_lt (e : LAggregate) (hw : e.Wf) (l : Nat) (L : ListLayout)
    (hl : e.layout[l]? = some L) : ∀ s ∈ L.starts, s < L.tags := by
  intro s hs
  rw [layoutFrom_starts _ _ _ l L hl] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  exact tagOf_lt L x (hw.2.2.2.2.2.2 l L.sizes (layout_sizes e l L hl) x hx)


theorem start_tag (e : LAggregate) (l : Nat) (L : ListLayout) (h : e.layout[l]? = some L)
    (x : List Nat) (hx : x ∈ e.startLines l) : L.tagOf x ∈ L.starts := by
  rw [layoutFrom_starts _ _ _ l L h]
  exact List.mem_map.2 ⟨x, hx, rfl⟩

theorem layout_of_lists (e : LAggregate) (l : Nat) (sizes : List Nat)
    (h : e.lists[l]? = some sizes) : ∃ L, e.layout[l]? = some L ∧ L.sizes = sizes := by
  have hl : l < e.layout.length := by
    rw [LAggregate.layout, layoutFrom_length]; exact (List.getElem?_eq_some_iff.1 h).1
  refine ⟨e.layout[l], List.getElem?_eq_getElem hl, ?_⟩
  have := layout_sizes e l _ (List.getElem?_eq_getElem hl)
  rw [h] at this; exact (Option.some.inj this).symm

theorem layout_pos (e : LAggregate) (hw : e.Wf) (l : Nat) (L : ListLayout)
    (h : e.layout[l]? = some L) : ∀ n ∈ L.sizes, 0 < n :=
  hw.2.1 _ (List.mem_of_getElem? (layout_sizes e l L h))

theorem alpha_tag (e : LAggregate) (t : TState) (d : Nat) (h : d < t.tags.length) :
    (t.alpha e).getD d 0 = t.tags.getD d 0 := by
  rw [alpha_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem alpha_count (e : LAggregate) (t : TState) (ht : t.tags.length = e.dims.length)
    (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L) (tag : Nat) (htag : tag < L.tags) :
    (t.alpha e).getD (L.base + tag) 0 =
      min 2 ((t.lists l).countP fun states => L.tagOf states == tag) := by
  have := assemble_get e.lists e.lineStarts e.dims.length 0 t.tags (fun i L => block L (t.lists i))
    l L tag ht
    (fun _ _ => block_length _ _) hl htag
  rw [alpha_eq, LAggregate.layout, this]
  simp [block, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htag]

theorem alpha_length (e : LAggregate) (t : TState) (ht : t.tags.length = e.dims.length) :
    (t.alpha e).length = e.total := by
  rw [alpha_eq, List.length_append, assemble_length _ _ _ fun _ _ => block_length _ _, ht]
  rfl

theorem wf_tags_length (e : LAggregate) (t : TState) (h : t.Wf e) :
    t.tags.length = e.dims.length := by
  simpa using h.1.1

theorem wf_line (e : LAggregate) (t : TState) (h : t.Wf e) (l : Nat) (L : ListLayout)
    (hl : e.layout[l]? = some L) : ∀ x ∈ t.lists l, Within L.sizes x :=
  h.2 l L.sizes (layout_sizes e l L hl)

/-! ## `lower_expr` -/

theorem foldl_and_eval (σ : AbsState) (f : Nat → TagExpr) :
    ∀ (ts : List Nat) (init : TagExpr),
      (ts.foldl (fun acc t => TagExpr.and acc (f t)) init).eval σ =
        (init.eval σ && ts.all fun t => (f t).eval σ)
  | [], init => by simp
  | t :: ts, init => by
    simp only [List.foldl_cons, List.all_cons]
    rw [foldl_and_eval σ f ts]; simp [TagExpr.eval, Bool.and_assoc]

theorem foldl_or_eval (σ : AbsState) (f : Nat → TagExpr) :
    ∀ (ts : List Nat) (init : TagExpr),
      (ts.foldl (fun acc t => TagExpr.or acc (f t)) init).eval σ =
        (init.eval σ || ts.any fun t => (f t).eval σ)
  | [], init => by simp
  | t :: ts, init => by
    simp only [List.foldl_cons, List.any_cons]
    rw [foldl_or_eval σ f ts]; simp [TagExpr.eval, Bool.or_assoc]

/-- A condition on one entity reads the same on its tag as on its states. -/
theorem evalTag_tagOf (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) (y : List Nat)
    (hy : Within L.sizes y) : ∀ (p : TagExpr), p.DimsIn L.sizes →
      evalTag L (L.tagOf y) p = p.eval y
  | .is d ss, h => by
    simp only [evalTag, TagExpr.eval]; rw [digit_tagOf L y hy d h hpos]
  | .not a, h => by simp only [evalTag, TagExpr.eval]; rw [evalTag_tagOf L hpos y hy a h]
  | .and a b, h => by
    simp only [evalTag, TagExpr.eval]
    rw [evalTag_tagOf L hpos y hy a h.1, evalTag_tagOf L hpos y hy b h.2]
  | .or a b, h => by
    simp only [evalTag, TagExpr.eval]
    rw [evalTag_tagOf L hpos y hy a h.1, evalTag_tagOf L hpos y hy b h.2]
  | .lit b, _ => rfl

theorem min2_eq_zero (n : Nat) : min 2 n = 0 ↔ n = 0 := by omega

/-- `lower_expr`: the lowered expression reads the capped counts exactly as
the expression reads the real lists (§7.14.5). -/
theorem lower_expr (e : LAggregate) (hw : e.Wf) (x : LExpr) (hx : x.WfIn e none)
    (t : TState) (ht : t.Wf e) :
    (lowerExpr e.layout x).eval (t.alpha e) = x.evalT t none := by
  have hlen := wf_tags_length e t ht
  induction x with
  | is d ss =>
    obtain ⟨hd, -⟩ := hx
    simp only [lowerExpr, TagExpr.eval, LExpr.evalT]
    rw [alpha_tag e t d (by omega)]
  | not a ih => simp only [lowerExpr, TagExpr.eval, LExpr.evalT]; rw [ih hx]
  | and a b iha ihb => simp only [lowerExpr, TagExpr.eval, LExpr.evalT]; rw [iha hx.1, ihb hx.2]
  | or a b iha ihb => simp only [lowerExpr, TagExpr.eval, LExpr.evalT]; rw [iha hx.1, ihb hx.2]
  | lit b => rfl
  | line d ss => rfl
  | sub a l d ss => rfl
  | data l p => rfl
  | value k => rfl
  | all l d ss =>
    obtain ⟨sizes, hs, n, hn, -⟩ := hx
    obtain ⟨L, hL, rfl⟩ := layout_of_lists e l sizes hs
    have hd : d < L.sizes.length := (List.getElem?_eq_some_iff.1 hn).1
    have hpos := layout_pos e hw l L hL
    have hwl := wf_line e t ht l L hL
    simp only [lowerExpr, hL, LExpr.evalT]
    rw [foldl_and_eval]
    simp only [TagExpr.eval, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.contains_iff_mem, and_imp]
    constructor
    · intro h y hy
      have hyw := hwl y hy
      have hlt := tagOf_lt L y hyw
      rw [← digit_tagOf L y hyw d hd hpos]
      cases hc : ss.contains (L.digit (L.tagOf y) d) with
      | true => simpa using hc
      | false =>
        have := h _ hlt hc
        rw [alpha_count e t hlen l L hL _ hlt] at this
        simp only [List.mem_singleton, min2_eq_zero, List.countP_eq_zero] at this
        exact absurd (by simp) (this y hy)
    · intro h tag hlt hc
      rw [alpha_count e t hlen l L hL _ hlt]
      simp only [List.mem_singleton, min2_eq_zero, List.countP_eq_zero]
      intro y hy hty
      have hyw := hwl y hy
      have := h y hy
      rw [← digit_tagOf L y hyw d hd hpos, show L.tagOf y = tag by simpa using hty] at this
      rw [← List.contains_iff_mem] at this
      rw [this] at hc; cases hc
  | each l p =>
    obtain ⟨sizes, hs, hp⟩ := hx
    obtain ⟨L, hL, rfl⟩ := layout_of_lists e l sizes hs
    have hpos := layout_pos e hw l L hL
    have hwl := wf_line e t ht l L hL
    simp only [lowerExpr, hL, LExpr.evalT]
    rw [foldl_and_eval]
    simp only [TagExpr.eval, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.contains_iff_mem, and_imp]
    constructor
    · intro h y hy
      have hyw := hwl y hy
      have hlt := tagOf_lt L y hyw
      rw [← evalTag_tagOf L hpos y hyw p hp]
      cases hc : evalTag L (L.tagOf y) p with
      | true => rfl
      | false =>
        have := h _ hlt hc
        rw [alpha_count e t hlen l L hL _ hlt] at this
        simp only [List.mem_singleton, min2_eq_zero, List.countP_eq_zero] at this
        exact absurd (by simp) (this y hy)
    · intro h tag hlt hc
      rw [alpha_count e t hlen l L hL _ hlt]
      simp only [List.mem_singleton, min2_eq_zero, List.countP_eq_zero]
      intro y hy hty
      have hyw := hwl y hy
      have := h y hy
      rw [← evalTag_tagOf L hpos y hyw p hp, show L.tagOf y = tag by simpa using hty] at this
      rw [this] at hc; cases hc
  | any l d ss =>
    obtain ⟨sizes, hs, n, hn, -⟩ := hx
    obtain ⟨L, hL, rfl⟩ := layout_of_lists e l sizes hs
    have hd : d < L.sizes.length := (List.getElem?_eq_some_iff.1 hn).1
    have hpos := layout_pos e hw l L hL
    have hwl := wf_line e t ht l L hL
    simp only [lowerExpr, hL, LExpr.evalT]
    rw [foldl_or_eval]
    simp only [TagExpr.eval, Bool.false_or]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, List.contains_iff_mem]
    constructor
    · rintro ⟨tag, ⟨hlt, hc⟩, hcount⟩
      rw [alpha_count e t hlen l L hL _ hlt] at hcount
      have hne : (t.lists l).countP (fun states => L.tagOf states == tag) ≠ 0 := by
        intro h0; rw [h0] at hcount; simp at hcount
      rw [Ne, List.countP_eq_zero] at hne
      simp only [Classical.not_forall, Classical.not_not] at hne
      obtain ⟨y, hy, hty⟩ := hne
      refine ⟨y, hy, ?_⟩
      rw [← digit_tagOf L y (hwl y hy) d hd hpos, show L.tagOf y = tag by simpa using hty]
      exact hc
    · rintro ⟨y, hy, hc⟩
      have hyw := hwl y hy
      refine ⟨L.tagOf y, ⟨tagOf_lt L y hyw, ?_⟩, ?_⟩
      · rw [digit_tagOf L y hyw d hd hpos]; exact hc
      · rw [alpha_count e t hlen l L hL _ (tagOf_lt L y hyw)]
        have hpos' : 0 < (t.lists l).countP (fun states => L.tagOf states == L.tagOf y) :=
          List.countP_pos_iff.2 ⟨y, hy, by simp⟩
        have : min 2 ((t.lists l).countP fun states => L.tagOf states == L.tagOf y) = 1 ∨
            min 2 ((t.lists l).countP fun states => L.tagOf states == L.tagOf y) = 2 := by omega
        rcases this with h | h <;> simp [h]

/-! ## `lower_init` -/

theorem mem_vectors : ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ 2) → cs ∈ vectors cs.length
  | [], _ => by simp [vectors]
  | c :: cs, h => by
    have ih := mem_vectors cs fun x hx => h x (by simp [hx])
    have hc := h c (by simp)
    simp only [List.length_cons, vectors, List.mem_flatMap, List.mem_map]
    refine ⟨c, ?_, cs, ih, rfl⟩
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with h | h | h <;> simp [h]

theorem zip_zipIdx_map (h : Nat → Nat) : ∀ (lays : List ListLayout) (k : Nat),
    lays.zip ((lays.zipIdx k).map fun p => h p.2) = (lays.zipIdx k).map fun p => (p.1, h p.2)
  | [], _ => rfl
  | L :: lays, k => by simp [List.zipIdx_cons, zip_zipIdx_map h lays (k + 1)]

theorem foldl_add_zero (f : Nat → Nat) (hf : ∀ d, f d = 0) :
    ∀ (l : List Nat) (a : Nat), l.foldl (fun acc d => acc + f d) a = a
  | [], _ => rfl
  | x :: l, a => by rw [List.foldl_cons, hf, Nat.add_zero]; exact foldl_add_zero f hf l a

theorem tagOf_zero (L : ListLayout) (n : Nat) : L.tagOf (List.replicate n 0) = 0 := by
  unfold ListLayout.tagOf
  apply foldl_add_zero
  intro d
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem block_start (L : ListLayout) (xs : List (List Nat)) (h : ∀ x ∈ xs, L.tagOf x = 0) :
    block L xs =
      if L.tags > 0 then (List.replicate L.tags 0).set 0 (min 2 xs.length)
      else List.replicate L.tags 0 := by
  apply List.ext_getElem
  · split <;> simp [block]
  · intro i h1 h2
    have hi : i < L.tags := by simpa [block] using h1
    simp only [block, List.getElem_map, List.getElem_range, show L.tags > 0 by omega, if_true,
      List.getElem_set, List.getElem_replicate]
    by_cases h0 : i = 0
    · subst h0
      simp only [if_true]
      congr 1
      rw [List.countP_eq_length]
      intro x hx; simp [h x hx]
    · have : (0 = i) = False := by simp; omega
      simp only [this, if_false]
      have : xs.countP (fun states => L.tagOf states == i) = 0 := by
        rw [List.countP_eq_zero]; intro x hx; simp [h x hx]; omega
      simp [this]

theorem assemble_zero : ∀ (lays : List ListLayout) (k : Nat),
    assemble lays k (fun _ L => List.replicate L.tags 0) =
      List.replicate ((lays.map (·.tags)).foldl (· + ·) 0) 0
  | [], _ => rfl
  | L :: lays, k => by
    rw [assemble_cons, assemble_zero lays]
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_add_init' _ (0 + L.tags), List.replicate_append_replicate]; simp

theorem mem_initials (e : AggregateDecl) (c : Create) (h : c ∈ e.creates) :
    c.start ∈ e.initials := by
  unfold AggregateDecl.initials
  cases hc : e.creates with
  | nil => rw [hc] at h; simp at h
  | cons a cs => simp only; rw [← hc]; exact List.mem_map.2 ⟨c, h, rfl⟩

/-- The counts of one owned list whose entities all have start tags are
one of its initial blocks. -/
theorem block_init (L : ListLayout) (xs : List (List Nat)) (h : ∀ x ∈ xs, L.tagOf x ∈ L.starts) :
    block L xs ∈ L.initBlocks := by
  unfold ListLayout.initBlocks
  rw [List.mem_filter]
  constructor
  · have := mem_vectors (block L xs) (by
      intro c hc
      simp only [block, List.mem_map] at hc
      obtain ⟨a, _, rfl⟩ := hc
      omega)
    simpa [block_length] using this
  · rw [List.all_eq_true]
    intro t ht
    have htl : t < L.tags := List.mem_range.1 ht
    by_cases hs : t ∈ L.starts
    · simp [hs]
    · have : xs.countP (fun states => L.tagOf states == t) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx heq
        apply hs
        have : L.tagOf x = t := by simpa using heq
        rw [← this]; exact h x hx
      simp [block, List.getD_eq_getElem?_getD, List.getElem?_range htl, this, hs]

theorem assemble_init : ∀ (lays : List ListLayout) (k : Nat) (g : Nat → ListLayout → List Nat),
    (∀ i L, lays[i]? = some L → g (k + i) L ∈ L.initBlocks) → assemble lays k g ∈ initCounts lays
  | [], _, _, _ => by simp [assemble, initCounts]
  | L :: lays, k, g, h => by
    rw [assemble_cons]
    simp only [initCounts, cross, List.mem_flatMap, List.mem_map]
    refine ⟨g k L, by simpa using h 0 L rfl, assemble lays (k + 1) g, ?_, rfl⟩
    exact assemble_init lays (k + 1) g fun i L' hi => by
      have := h (i + 1) L' (by simpa using hi)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this

/-- `lower_init`: a `new` action with any number of entities, each in start
states, is one of the lowered initial states (§7.14.7). -/
theorem lower_init (e : LAggregate) (c : Create) (hc : c ∈ e.creates)
    (t : TState) (htags : t.tags = c.start)
    (hstart : ∀ (l : Nat) (sizes : List Nat), e.lists[l]? = some sizes →
      ∀ x ∈ t.lists l, x ∈ e.startLines l) :
    t.alpha e ∈ e.lower.initials := by
  have hc' : ({ name := c.name, start := t.alpha e } : Create) ∈ e.lower.creates := by
    simp only [LAggregate.lower, LAggregate.starts, List.mem_flatMap, List.mem_map]
    refine ⟨c, hc, assemble e.layout 0 (fun i L => block L (t.lists i)), ?_, ?_⟩
    · apply assemble_init
      intro i L hi
      simp only [Nat.zero_add]
      apply block_init
      intro x hx
      exact start_tag e i L hi x (hstart i L.sizes (layout_sizes e i L hi) x hx)
    · rw [alpha_eq, htags]
  exact mem_initials _ _ hc'

/-! ## `lower_wf` -/

theorem layoutFrom_range : ∀ (lists : List (List Nat)) (ss : List (List (List Nat)))
    (base l : Nat) (L : ListLayout),
    (layoutFrom base lists ss)[l]? = some L →
    base ≤ L.base ∧
      L.base + L.tags ≤ base + ((layoutFrom base lists ss).map (·.tags)).foldl (· + ·) 0
  | [], _, _, _, _, h => by simp [layoutFrom] at h
  | s :: rest, ss, base, 0, L, h => by
    simp only [layoutFrom, List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [layoutFrom, List.map_cons, List.foldl_cons]
    rw [foldl_add_init' _ (0 + _)]; simp only [mkLayout]; omega
  | s :: rest, ss, base, l + 1, L, h => by
    simp only [layoutFrom, List.getElem?_cons_succ] at h
    have := layoutFrom_range rest ss.tail _ l L h
    simp only [layoutFrom, List.map_cons, List.foldl_cons]
    rw [foldl_add_init' _ (0 + _)]
    simp only [ListLayout.tags, mkLayout] at this ⊢; omega

theorem count_range (e : LAggregate) (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L)
    (tag : Nat) (h : tag < L.tags) : e.dims.length ≤ L.base + tag ∧ L.base + tag < e.total := by
  have := layoutFrom_range e.lists e.lineStarts e.dims.length l L hl
  simp only [LAggregate.total, LAggregate.layout]; omega

theorem lower_dims_length (e : LAggregate) : e.lower.dims.length = e.total := by
  simp [LAggregate.lower, LAggregate.total]

theorem lower_dim_low (e : LAggregate) (i : Nat) (h : i < e.dims.length)
    (h' : i < e.lower.dims.length) : e.lower.dims[i] = e.dims[i] := by
  simp [LAggregate.lower, List.getElem_append_left h]

theorem lower_dim_high (e : LAggregate) (i : Nat) (h : e.dims.length ≤ i)
    (h' : i < e.lower.dims.length) : e.lower.dims[i].states.length = 3 := by
  simp [LAggregate.lower, List.getElem_append_right h, countDimension]

theorem count_move_wf (e : LAggregate) (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L)
    (tag : Nat) (h : tag < L.tags) (sources : List Nat) (target : Nat) (ht : target ≤ 2)
    (hs : ∀ s ∈ sources, s ≤ 2) : Move.WfIn e.lower.dims ⟨L.base + tag, sources, target⟩ := by
  have hr := count_range e l L hl tag h
  have hlen := lower_dims_length e
  refine ⟨by simp only []; omega, ?_, ?_⟩
  · simp only []; rw [lower_dim_high e _ hr.1 (by omega)]; omega
  · intro s hs'; simp only []; rw [lower_dim_high e _ hr.1 (by omega)]; have := hs s hs'; omega

theorem count_is_wf (e : LAggregate) (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L)
    (tag : Nat) (h : tag < L.tags) (ss : List Nat) (hs : ∀ s ∈ ss, s ≤ 2) :
    (TagExpr.is (L.base + tag) ss).WfIn e.lower.dims := by
  have hr := count_range e l L hl tag h
  have hlen := lower_dims_length e
  refine ⟨by omega, ?_⟩
  intro s hs'; rw [lower_dim_high e _ hr.1 (by omega)]; have := hs s hs'; omega

theorem foldl_and_wf (dims : List Dimension) (f : Nat → TagExpr) :
    ∀ (ts : List Nat) (init : TagExpr), init.WfIn dims → (∀ t ∈ ts, (f t).WfIn dims) →
      (ts.foldl (fun acc t => TagExpr.and acc (f t)) init).WfIn dims
  | [], _, hi, _ => hi
  | t :: ts, init, hi, h =>
    foldl_and_wf dims f ts _ ⟨hi, h t (by simp)⟩ fun u hu => h u (by simp [hu])

theorem foldl_or_wf (dims : List Dimension) (f : Nat → TagExpr) :
    ∀ (ts : List Nat) (init : TagExpr), init.WfIn dims → (∀ t ∈ ts, (f t).WfIn dims) →
      (ts.foldl (fun acc t => TagExpr.or acc (f t)) init).WfIn dims
  | [], _, hi, _ => hi
  | t :: ts, init, hi, h =>
    foldl_or_wf dims f ts _ ⟨hi, h t (by simp)⟩ fun u hu => h u (by simp [hu])

theorem lowerExpr_wf (e : LAggregate) (line : Option (List Nat)) (x : LExpr)
    (hx : x.WfIn e line) : (lowerExpr e.layout x).WfIn e.lower.dims := by
  induction x with
  | is d ss =>
    obtain ⟨hd, hs⟩ := hx
    have hlen := lower_dims_length e
    have ht : e.dims.length ≤ e.total := by simp [LAggregate.total]
    refine ⟨by omega, ?_⟩
    intro s hs'; rw [lower_dim_low e d hd (by omega)]; exact hs s hs'
  | not a ih => exact ih hx
  | and a b iha ihb => exact ⟨iha hx.1, ihb hx.2⟩
  | or a b iha ihb => exact ⟨iha hx.1, ihb hx.2⟩
  | lit b => trivial
  | line d ss => trivial
  | sub a l d ss => trivial
  | data l p => trivial
  | value k => exact absurd hx id
  | all l d ss =>
    simp only [lowerExpr]
    cases hL : e.layout[l]? with
    | none => trivial
    | some L =>
      simp only
      refine foldl_and_wf _ _ _ (.lit true) (by simp [TagExpr.WfIn]) ?_
      intro t ht
      exact count_is_wf e l L hL t (by simpa using (List.mem_filter.1 ht).1) [0] (by simp)
  | each l p =>
    simp only [lowerExpr]
    cases hL : e.layout[l]? with
    | none => trivial
    | some L =>
      simp only
      refine foldl_and_wf _ _ _ (.lit true) (by simp [TagExpr.WfIn]) ?_
      intro t ht
      exact count_is_wf e l L hL t (by simpa using (List.mem_filter.1 ht).1) [0] (by simp)
  | any l d ss =>
    simp only [lowerExpr]
    cases hL : e.layout[l]? with
    | none => trivial
    | some L =>
      simp only
      refine foldl_or_wf _ _ _ (.lit false) (by simp [TagExpr.WfIn]) ?_
      intro t ht
      exact count_is_wf e l L hL t (by simpa using (List.mem_filter.1 ht).1) [1, 2]
        (by intro s hs; simp at hs; omega)

/-- What `Stmt.WfIn` gives about a leaf. -/
def LeafOk (e : LAggregate) : Leaf → Prop
  | .require g => g.WfIn e.lower.dims
  | .move m => m.WfIn e.dims
  | .line l d ss t => ∃ sizes ∈ e.lists[l]?, ∃ n ∈ sizes[d]?, t < n ∧ ∀ s ∈ ss, s < n
  | .each l body => ∃ sizes ∈ e.lists[l]?, Stmt.AllWfIn e (some sizes) body
  | .touch l => l < e.lists.length
  | .append l => l < e.lists.length
  | .remove l => l < e.lists.length

theorem mem_cross {α : Type} (ps qs : List (List α)) (x : List α) (h : x ∈ cross ps qs) :
    ∃ p ∈ ps, ∃ q ∈ qs, x = p ++ q := by
  simp only [cross, List.mem_flatMap, List.mem_map] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  exact ⟨p, hp, q, hq, rfl⟩

mutual
theorem stmtPaths_ok (e : LAggregate) : ∀ (s : Stmt), s.WfIn e none →
    ∀ path ∈ stmtPaths e.layout s, ∀ leaf ∈ path, LeafOk e leaf
  | .move m, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .call _, _, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp; simp at hl
  | .line l d ss t, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .touch l, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .append l, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .remove l, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .forEach l body, h, path, hp, leaf, hl => by
    simp only [stmtPaths, List.mem_singleton] at hp; subst hp
    simp only [List.mem_singleton] at hl; subst hl; exact h
  | .ite c thn els, h, path, hp, leaf, hl => by
    simp only [Stmt.WfIn] at h
    simp only [stmtPaths, LExpr.bound_wf c h.1, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact lowerExpr_wf e none c h.1
      · exact bodyPaths_ok e thn h.2.1 q hq leaf hl
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact lowerExpr_wf e none c h.1
      · exact bodyPaths_ok e els h.2.2 q hq leaf hl
  | .fail _, _, path, hp, _, _ => by simp [stmtPaths] at hp

theorem bodyPaths_ok (e : LAggregate) : ∀ (body : List Stmt), Stmt.AllWfIn e none body →
    ∀ path ∈ bodyPaths e.layout body, ∀ leaf ∈ path, LeafOk e leaf
  | [], _, path, hp, leaf, hl => by
    simp only [bodyPaths, List.mem_singleton] at hp; subst hp; simp at hl
  | s :: rest, h, path, hp, leaf, hl => by
    simp only [Stmt.AllWfIn] at h
    simp only [bodyPaths] at hp
    obtain ⟨p, hp', q, hq, rfl⟩ := mem_cross _ _ _ hp
    rcases List.mem_append.1 hl with hl | hl
    · exact stmtPaths_ok e s h.1 p hp' leaf hl
    · exact bodyPaths_ok e rest h.2 q hq leaf hl
end

theorem topPaths_ok (e : LAggregate)
    (hacts : ∀ a ∈ e.actions, a.guard.WfIn e none ∧ Stmt.AllWfIn e none a.body) :
    ∀ (fuel : Nat) (body : List Stmt), Stmt.AllWfIn e none body →
      ∀ path ∈ topPaths e.actions e.layout fuel body, ∀ leaf ∈ path, LeafOk e leaf
  | _, [], _, path, hp, leaf, hl => by
    have : path = [] := by cases ‹Nat› <;> simpa [topPaths] using hp
    subst this; simp at hl
  | 0, s :: rest, h, path, hp, leaf, hl => by
    simp only [Stmt.AllWfIn] at h
    have ih := topPaths_ok e hacts 0 rest h.2
    by_cases hcall : ∃ k, s = .call k
    · obtain ⟨k, rfl⟩ := hcall
      simp only [topPaths] at hp
      exact ih path hp leaf hl
    · have hp' : path ∈ cross (stmtPaths e.layout s) (topPaths e.actions e.layout 0 rest) := by
        cases s <;> first | exact absurd ⟨_, rfl⟩ hcall | simpa [topPaths] using hp
      obtain ⟨p, hp1, q, hq, rfl⟩ := mem_cross _ _ _ hp'
      rcases List.mem_append.1 hl with hl | hl
      · exact stmtPaths_ok e s h.1 p hp1 leaf hl
      · exact ih q hq leaf hl
  | fuel + 1, s :: rest, h, path, hp, leaf, hl => by
    simp only [Stmt.AllWfIn] at h
    have ih := topPaths_ok e hacts (fuel + 1) rest h.2
    by_cases hcall : ∃ k, s = .call k
    · obtain ⟨k, rfl⟩ := hcall
      simp only [topPaths] at hp
      cases hk : e.actions[k]? with
      | none => rw [hk] at hp; exact ih path hp leaf hl
      | some callee =>
        rw [hk] at hp
        have hcal := hacts callee (List.mem_of_getElem? hk)
        obtain ⟨p, hp1, q, hq, rfl⟩ := mem_cross _ _ _ hp
        rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨p', hp'', rfl⟩ := List.mem_map.1 hp1
          rcases List.mem_cons.1 hl with rfl | hl
          · exact lowerExpr_wf e none _ hcal.1
          · exact topPaths_ok e hacts fuel callee.body hcal.2 p' hp'' leaf hl
        · exact ih q hq leaf hl
    · have hp' : path ∈ cross (stmtPaths e.layout s)
          (topPaths e.actions e.layout (fuel + 1) rest) := by
        cases s <;> first | exact absurd ⟨_, rfl⟩ hcall | simpa [topPaths] using hp
      obtain ⟨p, hp1, q, hq, rfl⟩ := mem_cross _ _ _ hp'
      rcases List.mem_append.1 hl with hl | hl
      · exact stmtPaths_ok e s h.1 p hp1 leaf hl
      · exact ih q hq leaf hl

def PieceOk (e : LAggregate) (p : Piece) : Prop :=
  (∀ m ∈ p.moves, m.WfIn e.lower.dims) ∧ ∀ g ∈ p.guards, g.WfIn e.lower.dims

theorem pieceOk_empty (e : LAggregate) : PieceOk e {} :=
  ⟨(by intro m h; cases h), by intro g h; cases h⟩

theorem pieceOk_join (e : LAggregate) (a b : Piece) (ha : PieceOk e a) (hb : PieceOk e b) :
    PieceOk e (a.join b) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact ha.1 m h
    · exact hb.1 m h
  · intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact ha.2 g h
    · exact hb.2 g h

theorem move_low_wf (e : LAggregate) (m : Move) (h : m.WfIn e.dims) : m.WfIn e.lower.dims := by
  obtain ⟨hd, ht, hs⟩ := h
  have hlen := lower_dims_length e
  have htot : e.dims.length ≤ e.total := by simp [LAggregate.total]
  refine ⟨by omega, ?_, ?_⟩
  · rw [lower_dim_low e _ hd (by omega)]; exact ht
  · intro s hs'; rw [lower_dim_low e _ hd (by omega)]; exact hs s hs'

theorem leave_wf (e : LAggregate) (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L)
    (tag : Nat) (h : tag < L.tags) : ∀ m ∈ leave (L.base + tag), m.WfIn e.lower.dims := by
  intro m hm
  simp only [leave, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    exact count_move_wf e l L hl tag h _ _ (by omega) (by intro s hs; simp at hs; omega)

theorem arrive_wf (e : LAggregate) (l : Nat) (L : ListLayout) (hl : e.layout[l]? = some L)
    (tag : Nat) (h : tag < L.tags) : ∀ m ∈ arrive (L.base + tag), m.WfIn e.lower.dims := by
  intro m hm
  simp only [arrive, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl <;>
    exact count_move_wf e l L hl tag h _ _ (by omega) (by intro s hs; simp at hs; omega)

theorem group_fold_lt (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) :
    ∀ (group : List (Nat × List Nat × Nat)) (s : Nat), s < L.tags →
      (∀ g ∈ group, ∀ hd : g.1 < L.sizes.length, g.2.2 < L.sizes[g.1]) →
      group.foldl (fun t (g : Nat × List Nat × Nat) => L.withDigit t g.1 g.2.2) s < L.tags
  | [], _, hs, _ => hs
  | g :: group, s, hs, h => by
    simp only [List.foldl_cons]
    exact group_fold_lt L hpos group _ (withDigit_lt L s g.1 g.2.2 hs hpos (h g (by simp)))
      fun g' hg' => h g' (by simp [hg'])

/-- The members by key of list `l` along a path. -/
def keyGroup (l : Nat) (path : List Leaf) : List (Nat × List Nat × Nat) :=
  path.filterMap fun leaf =>
    match leaf with
    | .line l' d ss t => if l' = l then some (d, ss, t) else none
    | _ => none

theorem keyGroup_ok (e : LAggregate) (l : Nat) (L : ListLayout) (hL : e.layout[l]? = some L)
    (path : List Leaf) (hpath : ∀ leaf ∈ path, LeafOk e leaf) :
    ∀ g ∈ keyGroup l path, ∃ hd : g.1 < L.sizes.length,
      g.2.2 < L.sizes[g.1] ∧ ∀ s ∈ g.2.1, s < L.sizes[g.1] := by
  intro g hg
  simp only [keyGroup, List.mem_filterMap] at hg
  obtain ⟨leaf, hleaf, hg⟩ := hg
  have hok := hpath leaf hleaf
  cases leaf with
  | line l' d ss t =>
    simp only at hg
    split at hg
    · next heq =>
      subst heq
      simp only [Option.some.injEq] at hg; subst hg
      obtain ⟨sizes, hs, n, hn, htn, hss⟩ := hok
      have h1 := layout_sizes e l' L hL
      have h2 : e.lists[l']? = some sizes := hs
      rw [h1] at h2
      have h3 : L.sizes = sizes := Option.some.inj h2
      subst h3
      obtain ⟨hd, hn'⟩ := List.getElem?_eq_some_iff.1 hn
      subst hn'
      exact ⟨hd, htn, hss⟩
    · cases hg
  | _ => simp at hg

theorem byKey_ok (e : LAggregate) (hw : e.Wf) (l : Nat) (path : List Leaf)
    (hpath : ∀ leaf ∈ path, LeafOk e leaf) : ∀ p ∈ byKey e.layout l path, PieceOk e p := by
  intro p hp
  unfold byKey at hp
  cases hL : e.layout[l]? with
  | none => rw [hL] at hp; simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
  | some L =>
    rw [hL] at hp
    simp only [List.mem_flatMap, List.mem_range] at hp
    obtain ⟨s, hs, hp⟩ := hp
    split at hp
    · have hlt := group_fold_lt L (layout_pos e hw l L hL) (keyGroup l path) s hs
        (fun g hg hd => (keyGroup_ok e l L hL path hpath g hg).2.1)
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        refine ⟨(by intro m h; cases h), ?_⟩
        intro g hg
        simp only [List.mem_singleton] at hg; subst hg
        exact count_is_wf e l L hL s hs _ (by intro x hx; simp at hx; omega)
      · simp only [List.mem_flatMap, List.mem_map] at hp
        obtain ⟨src, hsrc, tgt, htgt, rfl⟩ := hp
        refine ⟨?_, (by intro g h; cases h)⟩
        intro m hm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl
        · exact leave_wf e l L hL s hs _ hsrc
        · exact arrive_wf e l L hL _ hlt _ htgt
    · cases hp

theorem condVariants_ok (e : LAggregate) (line : Option (List Nat)) : ∀ (c : LExpr),
    c.WfIn e line → ∀ p ∈ condVariants c, ∀ a ∈ p.1, a.WfIn e none
  | .is d ss, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [List.mem_singleton] at ha; subst ha; exact h)
  | .all l d ss, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [List.mem_singleton] at ha; subst ha; exact h)
  | .any l d ss, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [List.mem_singleton] at ha; subst ha; exact h)
  | .each l q, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> (simp only [List.mem_singleton] at ha; subst ha; exact h)
  | .line d ss, _, p, hp, a, ha => by
    simp only [condVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .sub b l d ss, _, p, hp, a, ha => by
    simp only [condVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .data l q, _, p, hp, a, ha => by
    simp only [condVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .lit b, _, p, hp, a, ha => by
    simp only [condVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .not x, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact condVariants_ok e line x h q hq a ha
  | .and x y, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, hr, rfl⟩ := hp
    rcases List.mem_append.1 ha with ha | ha
    · exact condVariants_ok e line x h.1 q hq a ha
    · exact condVariants_ok e line y h.2 r hr a ha
  | .or x y, h, p, hp, a, ha => by
    simp only [condVariants, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, hr, rfl⟩ := hp
    rcases List.mem_append.1 ha with ha | ha
    · exact condVariants_ok e line x h.1 q hq a ha
    · exact condVariants_ok e line y h.2 r hr a ha

mutual
theorem stmtVariants_ok (e : LAggregate) (line : Option (List Nat)) : ∀ (s : Stmt),
    s.WfIn e line → ∀ p ∈ stmtVariants s, ∀ a ∈ p.1, a.WfIn e none
  | .ite c thn els, h, p, hp, a, ha => by
    simp only [Stmt.WfIn] at h
    simp only [stmtVariants, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, hr, u, hu, rfl⟩ := hp
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact condVariants_ok e line c h.1 q hq a ha
    · exact bodyVariants_ok e line thn h.2.1 r hr a ha
    · exact bodyVariants_ok e line els h.2.2 u hu a ha
  | .move _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .call _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .line _ _ _ _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .touch _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .append _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .remove _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .forEach _ _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha
  | .fail _, _, p, hp, a, ha => by
    simp only [stmtVariants, List.mem_singleton] at hp; subst hp; cases ha

theorem bodyVariants_ok (e : LAggregate) (line : Option (List Nat)) : ∀ (body : List Stmt),
    Stmt.AllWfIn e line body → ∀ p ∈ bodyVariants body, ∀ a ∈ p.1, a.WfIn e none
  | [], _, p, hp, a, ha => by
    simp only [bodyVariants, List.mem_singleton] at hp; subst hp; cases ha
  | s :: rest, h, p, hp, a, ha => by
    simp only [Stmt.AllWfIn] at h
    simp only [bodyVariants, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, r, hr, rfl⟩ := hp
    rcases List.mem_append.1 ha with ha | ha
    · exact stmtVariants_ok e line s h.1 q hq a ha
    · exact bodyVariants_ok e line rest h.2 r hr a ha
end

theorem vectors_le : ∀ (n : Nat) (cs : List Nat), cs ∈ vectors n → ∀ c ∈ cs, c ≤ 2
  | 0, cs, h, c, hc => by simp [vectors] at h; subst h; cases hc
  | n + 1, cs, h, c, hc => by
    simp only [vectors, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    · simp at hx; omega
    · exact vectors_le n ys hys c hc

theorem getD_le (cs : List Nat) (h : ∀ c ∈ cs, c ≤ 2) (i : Nat) : cs.getD i 0 ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : cs[i]? with
  | none => simp
  | some c => exact h c (List.mem_of_getElem? hi)

theorem mem_of_mem_zipIdx {α : Type} : ∀ (l : List α) (k : Nat) (x : α) (i : Nat),
    (x, i) ∈ l.zipIdx k → x ∈ l
  | [], _, _, _, h => by simp at h
  | y :: l, k, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx l (k + 1) x i h)

theorem eachPieces_ok (e : LAggregate) (l : Nat) (body : List Stmt)
    (h : ∃ sizes ∈ e.lists[l]?, Stmt.AllWfIn e (some sizes) body) :
    ∀ p ∈ eachPieces e.layout l body, PieceOk e p := by
  intro p hp
  obtain ⟨sizes, -, hbody⟩ := h
  unfold eachPieces at hp
  cases hL : e.layout[l]? with
  | none => rw [hL] at hp; simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
  | some L =>
    rw [hL] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    obtain ⟨⟨atoms, pure⟩, hvar, counts, ⟨hcounts, -⟩, rfl⟩ := hp
    refine ⟨?_, ?_⟩
    · intro m hm
      simp only [eachPiece, List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      have ht' : t < L.tags := by simpa using (List.mem_filter.1 ht).1
      exact count_move_wf e l L hL t ht' _ _ (by omega)
        (by intro s hs; simp only [List.mem_singleton] at hs; subst hs; omega)
    · intro g hg
      simp only [eachPiece, List.mem_append, List.mem_map] at hg
      rcases hg with ⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩
      · exact lowerExpr_wf e none a (bodyVariants_ok e _ body hbody _ hvar a ha)
      · exact count_is_wf e l L hL t (by simpa using (List.mem_filter.1 ht).1) [0] (by simp)

theorem leafPieces_ok (e : LAggregate) (hw : e.Wf) (path : List Leaf)
    (hpath : ∀ leaf ∈ path, LeafOk e leaf) (done : List Nat) (leaf : Leaf) (hleaf : LeafOk e leaf) :
    ∀ p ∈ (leafPieces e.layout path done leaf).1, PieceOk e p := by
  intro p hp
  cases leaf with
  | require g =>
    simp only [leafPieces, List.mem_singleton] at hp; subst hp
    exact ⟨(by intro m h; cases h), by intro g' h; simp only [List.mem_singleton] at h; subst h; exact hleaf⟩
  | move m =>
    simp only [leafPieces, List.mem_singleton] at hp; subst hp
    exact ⟨(by intro m' h; simp only [List.mem_singleton] at h; subst h; exact move_low_wf e _ hleaf),
      by intro g h; cases h⟩
  | append l =>
    simp only [leafPieces] at hp
    cases hL : e.layout[l]? with
    | none => rw [hL] at hp; simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
    | some L =>
      rw [hL] at hp
      simp only [List.mem_map] at hp
      obtain ⟨m, hm, rfl⟩ := hp
      refine ⟨?_, (by intro g h; cases h)⟩
      intro m' h; simp only [List.mem_singleton] at h; subst h
      obtain ⟨st, hst, hm⟩ := List.mem_flatMap.1 hm
      exact arrive_wf e l L hL st (starts_lt e hw l L hL st hst) _ hm
  | remove l =>
    simp only [leafPieces] at hp
    cases hL : e.layout[l]? with
    | none => rw [hL] at hp; simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
    | some L =>
      rw [hL] at hp
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
      obtain ⟨t, ht, m, hm, rfl⟩ := hp
      refine ⟨?_, (by intro g h; cases h)⟩
      intro m' h; simp only [List.mem_singleton] at h; subst h
      exact leave_wf e l L hL t ht _ hm
  | line l d ss t =>
    simp only [leafPieces] at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
    · exact byKey_ok e hw l path hpath p hp
  | touch l =>
    simp only [leafPieces] at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e
    · exact byKey_ok e hw l path hpath p hp
  | each l body =>
    simp only [leafPieces] at hp
    exact eachPieces_ok e l body hleaf p hp

theorem piecesFrom_ok (e : LAggregate) (hw : e.Wf) (path : List Leaf)
    (hpath : ∀ leaf ∈ path, LeafOk e leaf) : ∀ (rest : List Leaf) (done : List Nat)
      (acc : List Piece), (∀ leaf ∈ rest, LeafOk e leaf) → (∀ p ∈ acc, PieceOk e p) →
      ∀ p ∈ piecesFrom e.layout path rest done acc, PieceOk e p
  | [], _, acc, _, hacc, p, hp => hacc p (by simpa [piecesFrom] using hp)
  | leaf :: rest, done, acc, hrest, hacc, p, hp => by
    simp only [piecesFrom] at hp
    refine piecesFrom_ok e hw path hpath rest _ _ (fun x hx => hrest x (by simp [hx])) ?_ p hp
    intro q hq
    simp only [List.mem_flatMap, List.mem_map] at hq
    obtain ⟨a, ha, b, hb, rfl⟩ := hq
    exact pieceOk_join e a b (hacc a ha)
      (leafPieces_ok e hw path hpath done leaf (hrest leaf (by simp)) b hb)

theorem foldl_and_wf' (dims : List Dimension) :
    ∀ (gs : List TagExpr) (init : TagExpr), init.WfIn dims → (∀ g ∈ gs, g.WfIn dims) →
      (gs.foldl (fun acc g => TagExpr.and acc g) init).WfIn dims
  | [], _, hi, _ => hi
  | g :: gs, init, hi, h =>
    foldl_and_wf' dims gs _ ⟨hi, h g (by simp)⟩ fun u hu => h u (by simp [hu])

theorem steps_ok (e : LAggregate) (hw : e.Wf) (a : LAction) (ha : a ∈ e.actions) :
    ∀ b ∈ e.steps a, (∀ m ∈ b.moves, m.WfIn e.lower.dims) ∧ b.guard.WfIn e.lower.dims := by
  intro b hb
  have hact := hw.2.2.1 a ha
  have hguard := lowerExpr_wf e none a.guard hact.1
  unfold LAggregate.steps at hb
  simp only at hb
  split at hb
  · cases hb
  · split at hb
    · simp only [List.mem_singleton] at hb; subst hb
      exact ⟨(by intro m h; cases h), hguard⟩
    · simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨path, hpath, piece, hpiece, rfl⟩ := hb
      have hleaves : ∀ leaf ∈ Leaf.require (lowerExpr e.layout a.guard) :: path, LeafOk e leaf := by
        intro leaf hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact hguard
        · exact topPaths_ok e hw.2.2.1 _ a.body hact.2 path hpath leaf hl
      have hok := piecesFrom_ok e hw _ hleaves _ [] [{}] hleaves
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact pieceOk_empty e)
        piece hpiece
      exact ⟨hok.1, foldl_and_wf' _ _ _ (by simp [TagExpr.WfIn]) hok.2⟩

theorem set_wfState (d : AggregateDecl) (σ : AbsState) (h : d.WfState σ) (i v : Nat)
    (hv : ∀ hi : i < d.dims.length, v < d.dims[i].states.length) : d.WfState (σ.set i v) := by
  obtain ⟨hlen, hin⟩ := h
  refine ⟨by simp [hlen], ?_⟩
  intro j h1 h2
  simp only [List.getElem_set]
  split
  · subst_vars; exact hv h2
  · exact hin j (by simpa using h1) h2

theorem vectors_length : ∀ (n : Nat) (cs : List Nat), cs ∈ vectors n → cs.length = n
  | 0, cs, h => by simp [vectors] at h; subst h; rfl
  | n + 1, cs, h => by
    simp only [vectors, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, ys, hys, rfl⟩ := h
    simp [vectors_length n ys hys]

theorem initCounts_ok : ∀ (lays : List ListLayout) (counts : List Nat), counts ∈ initCounts lays →
    counts.length = (lays.map (·.tags)).foldl (· + ·) 0 ∧ ∀ c ∈ counts, c ≤ 2
  | [], counts, h => by simp [initCounts] at h; subst h; simp
  | L :: lays, counts, h => by
    simp only [initCounts, cross, List.mem_flatMap, List.mem_map] at h
    obtain ⟨b, hb, rest, hr, rfl⟩ := h
    have hb' := (List.mem_filter.1 hb).1
    obtain ⟨ih1, ih2⟩ := initCounts_ok lays rest hr
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, vectors_length _ b hb', ih1, List.map_cons, List.foldl_cons]
      rw [foldl_add_init' _ (0 + L.tags)]; omega
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact vectors_le _ b hb' c hc
      · exact ih2 c hc

theorem starts_ok (e : LAggregate) (hw : e.Wf) : ∀ c ∈ e.lower.creates, e.lower.WfState c.start := by
  intro c hc
  simp only [LAggregate.lower, LAggregate.starts, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c0, hc0, counts, hcounts, rfl⟩ := hc
  obtain ⟨hlen, hle⟩ := initCounts_ok _ counts hcounts
  obtain ⟨hlen0, hin0⟩ := hw.2.2.2.1 c0 hc0
  have hD := lower_dims_length e
  have htot : e.total = e.dims.length + (e.layout.map (·.tags)).foldl (· + ·) 0 := rfl
  refine ⟨(by simp [hD, hlen0, hlen, htot]), ?_⟩
  intro i h1 h2
  by_cases hi : i < c0.start.length
  · rw [List.getElem_append_left hi, lower_dim_low e i (by omega) h2]
    exact hin0 i hi (by omega)
  · rw [List.getElem_append_right (by omega), lower_dim_high e i (by omega) h2]
    have := hle (counts[i - c0.start.length]'(by simp at h1; omega)) (List.getElem_mem _)
    omega

/-- `lower_wf`: lowering preserves well-formedness, so the proved checker's
theorems apply to the lowered aggregate. -/
theorem lower_wf (e : LAggregate) (hw : e.Wf) : e.lower.Wf := by
  refine ⟨?_, ?_, starts_ok e hw, ?_, ?_⟩
  · intro d hd
    simp only [LAggregate.lower, List.mem_append, List.mem_replicate] at hd
    rcases hd with hd | ⟨-, rfl⟩
    · exact hw.1 d hd
    · simp [countDimension]
  · intro b hb
    simp only [LAggregate.lower, List.mem_flatMap] at hb
    obtain ⟨a, ha, hb⟩ := hb
    exact steps_ok e hw a ha b hb
  · intro inv hinv
    simp only [LAggregate.lower, List.mem_map] at hinv
    obtain ⟨p, hp, rfl⟩ := hinv
    exact lowerExpr_wf e none p.2 (hw.2.2.2.2.1 p hp)
  · have : (e.lower.invariants.map (·.name)) = e.invariants.map (·.1) := by
      simp [LAggregate.lower, List.map_map, Function.comp_def]
    rw [this]; exact hw.2.2.2.2.2.1

/-! ## `lower_steps`: from a body to one branch path -/

/-- One leaf of a branch path on tag states; `σ0` is the abstract state
before the step, which the lowered conditions are read on. -/
inductive LStep (σ0 : AbsState) (t : TState) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    Leaf → TState → TState → Prop where
  | require (g : TagExpr) (c : TState) : g.eval σ0 = true → LStep σ0 t pick dims (.require g) c c
  | move (m : Move) (c : TState) :
      m.sources.contains (t.tags.getD m.dim 0) = true →
      LStep σ0 t pick dims (.move m) c (c.setTag m.dim m.target)
  | line (l d : Nat) (ss : List Nat) (target : Nat) (c : TState) :
      pick l < (t.lists l).length →
      ss.contains (((t.lists l).getD (pick l) []).getD d 0) = true →
      LStep σ0 t pick dims (.line l d ss target) c
        (c.setList l ((c.lists l).set (pick l) (((c.lists l).getD (pick l) []).set d target)))
  | touch (l : Nat) (c : TState) :
      pick l < (t.lists l).length → LStep σ0 t pick dims (.touch l) c c
  | append (l : Nat) (x : List Nat) (c : TState) :
      x ∈ dims l → LStep σ0 t pick dims (.append l) c (c.setList l (t.lists l ++ [x]))
  | remove (l i : Nat) (c : TState) :
      i < (t.lists l).length →
      LStep σ0 t pick dims (.remove l) c (c.setList l ((t.lists l).eraseIdx i))
  | each (l : Nat) (body : List Stmt) (O : Nat → LExpr → Bool) (items : List (List Nat))
      (c : TState) :
      eachAll t body O (t.lists l) = some items →
      LStep σ0 t pick dims (.each l body) c (c.setList l items)

inductive LRun (σ0 : AbsState) (t : TState) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    List Leaf → TState → TState → Prop where
  | nil (c : TState) : LRun σ0 t pick dims [] c c
  | cons (leaf : Leaf) (rest : List Leaf) (c c' c'' : TState) :
      LStep σ0 t pick dims leaf c c' → LRun σ0 t pick dims rest c' c'' →
      LRun σ0 t pick dims (leaf :: rest) c c''

theorem LRun.append {σ0 : AbsState} {t : TState} {pick : Nat → Nat} {dims : Nat → List (List Nat)} :
    ∀ {p q : List Leaf} {c c' c'' : TState}, LRun σ0 t pick dims p c c' →
      LRun σ0 t pick dims q c' c'' → LRun σ0 t pick dims (p ++ q) c c''
  | [], _, _, _, _, h1, h2 => by cases h1; exact h2
  | _ :: _, _, _, _, _, h1, h2 => by
    cases h1 with
    | cons _ _ _ _ _ hs hr => exact .cons _ _ _ _ _ hs (LRun.append hr h2)

theorem mem_cross_intro {α : Type} (ps qs : List (List α)) (p q : List α) (hp : p ∈ ps)
    (hq : q ∈ qs) : p ++ q ∈ cross ps qs := by
  simp only [cross, List.mem_flatMap, List.mem_map]
  exact ⟨p, hp, q, hq, rfl⟩

mutual
theorem tstmt_paths (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    ∀ (s : Stmt), s.WfIn e none → ∀ (c c' : TState), TStmt t pick dims s c c' →
      ∃ p ∈ stmtPaths e.layout s, LRun (t.alpha e) t pick dims p c c'
  | .move m, _, c, c', h => by
    cases h with
    | move _ _ hsrc => exact ⟨[.move m], by simp [stmtPaths], .cons _ _ _ _ _ (.move m c hsrc) (.nil _)⟩
  | .call _, _, _, _, h => by cases h
  | .line l d ss target, _, c, c', h => by
    cases h with
    | line _ _ _ _ _ h1 h2 =>
      exact ⟨[.line l d ss target], by simp [stmtPaths],
        .cons _ _ _ _ _ (.line l d ss target c h1 h2) (.nil _)⟩
  | .touch l, _, c, c', h => by
    cases h with
    | touch _ _ h1 => exact ⟨[.touch l], by simp [stmtPaths], .cons _ _ _ _ _ (.touch l c h1) (.nil _)⟩
  | .append l, _, c, c', h => by
    cases h with
    | append _ x _ hx =>
      exact ⟨[.append l], by simp [stmtPaths], .cons _ _ _ _ _ (.append l x c hx) (.nil _)⟩
  | .remove l, _, c, c', h => by
    cases h with
    | remove _ i _ h1 =>
      exact ⟨[.remove l], by simp [stmtPaths], .cons _ _ _ _ _ (.remove l i c h1) (.nil _)⟩
  | .forEach l body, _, c, c', h => by
    cases h with
    | forEach _ _ O items _ h1 =>
      exact ⟨[.each l body], by simp [stmtPaths], .cons _ _ _ _ _ (.each l body O items c h1) (.nil _)⟩
  | .ite cond thn els, hwf, c, c', h => by
    simp only [Stmt.WfIn] at hwf
    cases h with
    | iteThen _ _ _ _ _ hc hb =>
      obtain ⟨q, hq, hrun⟩ := tbody_paths e hw t ht pick dims thn hwf.2.1 c c' hb
      refine ⟨Leaf.require (lowerExpr e.layout cond) :: q, ?_, .cons _ _ _ _ _ (.require _ c ?_) hrun⟩
      · simp only [stmtPaths, LExpr.bound_wf cond hwf.1, List.mem_append, List.mem_map]
        exact Or.inl ⟨q, hq, rfl⟩
      · rw [lower_expr e hw cond hwf.1 t ht]; exact hc
    | iteElse _ _ _ _ _ hc hb =>
      obtain ⟨q, hq, hrun⟩ := tbody_paths e hw t ht pick dims els hwf.2.2 c c' hb
      refine ⟨Leaf.require (.not (lowerExpr e.layout cond)) :: q, ?_,
        .cons _ _ _ _ _ (.require _ c ?_) hrun⟩
      · simp only [stmtPaths, LExpr.bound_wf cond hwf.1, List.mem_append, List.mem_map]
        exact Or.inr ⟨q, hq, rfl⟩
      · simp only [TagExpr.eval]; rw [lower_expr e hw cond hwf.1 t ht, hc]; rfl
  | .fail _, _, _, _, h => by cases h

theorem tbody_paths (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (pick : Nat → Nat) (dims : Nat → List (List Nat)) :
    ∀ (body : List Stmt), Stmt.AllWfIn e none body → ∀ (c c' : TState),
      TBody t pick dims body c c' → ∃ p ∈ bodyPaths e.layout body, LRun (t.alpha e) t pick dims p c c'
  | [], _, c, c', h => by
    cases h with
    | nil => exact ⟨[], by simp [bodyPaths], .nil _⟩
  | s :: rest, hwf, c, c', h => by
    simp only [Stmt.AllWfIn] at hwf
    cases h with
    | cons _ _ _ mid _ hs hr =>
      obtain ⟨p, hp, h1⟩ := tstmt_paths e hw t ht pick dims s hwf.1 c mid hs
      obtain ⟨q, hq, h2⟩ := tbody_paths e hw t ht pick dims rest hwf.2 mid c' hr
      exact ⟨p ++ q, by simp only [bodyPaths]; exact mem_cross_intro _ _ p q hp hq, h1.append h2⟩
end

theorem topPaths_noCalls (acts : List LAction) (lay : List ListLayout) :
    ∀ (fuel : Nat) (body : List Stmt), Stmt.noCallsAll body = true →
      topPaths acts lay fuel body = bodyPaths lay body
  | fuel, [], _ => by cases fuel <;> simp [topPaths, bodyPaths]
  | fuel, s :: rest, h => by
    simp only [Stmt.noCallsAll, Bool.and_eq_true] at h
    have ih := topPaths_noCalls acts lay fuel rest h.2
    cases fuel <;> cases s <;> first | (simp [Stmt.noCalls] at h; done) | simp [topPaths, bodyPaths, ih]

/-! ## Choosing one alternative per leaf -/

def Choice (lay : List ListLayout) (path : List Leaf) : List Leaf → List Nat → List Piece → Prop
  | [], _, bs => bs = []
  | leaf :: rest, done, bs =>
    ∃ b bs', bs = b :: bs' ∧ b ∈ (leafPieces lay path done leaf).1 ∧
      Choice lay path rest (leafPieces lay path done leaf).2 bs'

theorem choice_mem (lay : List ListLayout) (path : List Leaf) :
    ∀ (rest : List Leaf) (done : List Nat) (acc : List Piece) (a : Piece) (bs : List Piece),
      a ∈ acc → Choice lay path rest done bs →
      bs.foldl Piece.join a ∈ piecesFrom lay path rest done acc
  | [], _, acc, a, bs, ha, h => by
    simp only [Choice] at h; subst h; simpa [piecesFrom] using ha
  | leaf :: rest, done, acc, a, bs, ha, h => by
    obtain ⟨b, bs', rfl, hb, hrest⟩ := h
    simp only [piecesFrom, List.foldl_cons]
    apply choice_mem lay path rest _ _ (a.join b) bs' _ hrest
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, b, hb, rfl⟩

theorem foldl_join_moves : ∀ (bs : List Piece) (a : Piece),
    (bs.foldl Piece.join a).moves = a.moves ++ bs.flatMap (·.moves)
  | [], a => by simp
  | b :: bs, a => by simp [foldl_join_moves bs, Piece.join, List.append_assoc]

theorem foldl_join_guards : ∀ (bs : List Piece) (a : Piece),
    (bs.foldl Piece.join a).guards = a.guards ++ bs.flatMap (·.guards)
  | [], a => by simp
  | b :: bs, a => by simp [foldl_join_guards bs, Piece.join, List.append_assoc]

/-! ## Counting entities per tag -/

/-- The number of entities of a list with a given tag. -/
def cnt (L : ListLayout) (xs : List (List Nat)) (tag : Nat) : Nat :=
  xs.countP fun states => L.tagOf states == tag

theorem block_getD (L : ListLayout) (xs : List (List Nat)) (j : Nat) (h : j < L.tags) :
    (block L xs).getD j 0 = min 2 (cnt L xs j) := by
  simp [block, cnt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]

theorem getD_set (b : List Nat) (k v j : Nat) :
    (b.set k v).getD j 0 = if k = j ∧ k < b.length then v else b.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hk : k = j
  · subst hk
    by_cases hl : k < b.length
    · simp [hl]
    · simp [hl]
  · simp [hk]

theorem block_eq_of (L : ListLayout) (items : List (List Nat)) (b : List Nat)
    (hlen : b.length = L.tags) (h : ∀ j, j < L.tags → b.getD j 0 = min 2 (cnt L items j)) :
    b = block L items := by
  apply List.ext_getElem
  · rw [hlen, block_length]
  · intro j h1 h2
    have hj : j < L.tags := by omega
    have e1 := h j hj
    have e2 := block_getD L items j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at e1 e2
    rw [e1, e2]

theorem cnt_append (L : ListLayout) (xs : List (List Nat)) (z : List Nat) (tag : Nat) :
    cnt L (xs ++ [z]) tag = cnt L xs tag + if L.tagOf z = tag then 1 else 0 := by
  simp only [cnt, List.countP_append, List.countP_cons, List.countP_nil, beq_iff_eq]; omega

theorem cnt_eraseIdx (L : ListLayout) (tag : Nat) : ∀ (xs : List (List Nat)) (i : Nat)
    (h : i < xs.length),
    cnt L xs tag = cnt L (xs.eraseIdx i) tag + if L.tagOf xs[i] = tag then 1 else 0
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by
    simp only [cnt, List.eraseIdx_cons_zero, List.countP_cons, List.getElem_cons_zero, beq_iff_eq]
  | x :: xs, i + 1, h => by
    have ih := cnt_eraseIdx L tag xs i (by simpa using h)
    simp only [cnt, List.eraseIdx_cons_succ, List.countP_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem cnt_set (L : ListLayout) (tag : Nat) (y : List Nat) : ∀ (xs : List (List Nat)) (p : Nat)
    (h : p < xs.length),
    cnt L (xs.set p y) tag + (if L.tagOf xs[p] = tag then 1 else 0) =
      cnt L xs tag + if L.tagOf y = tag then 1 else 0
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by
    simp only [cnt, List.set_cons_zero, List.countP_cons, List.getElem_cons_zero, beq_iff_eq]; omega
  | x :: xs, p + 1, h => by
    have ih := cnt_set L tag y xs p (by simpa using h)
    simp only [cnt, List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem cnt_pos (L : ListLayout) (xs : List (List Nat)) (p : Nat) (h : p < xs.length) :
    1 ≤ cnt L xs (L.tagOf xs[p]) :=
  List.countP_pos_iff.2 ⟨xs[p], List.getElem_mem h, by simp⟩

theorem leave_choice (d n : Nat) (hn : 1 ≤ n) :
    ∃ m ∈ leave d, m.dim = d ∧ m.sources.contains (min 2 n) = true ∧ m.target = min 2 (n - 1) := by
  have : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  rcases this with h | h | h
  · exact ⟨⟨d, [1], 0⟩, by simp [leave], rfl, by subst h; rfl, by subst h; rfl⟩
  · exact ⟨⟨d, [2], 1⟩, by simp [leave], rfl, by subst h; rfl, by subst h; rfl⟩
  · have h1 : min 2 n = 2 := by omega
    have h2 : min 2 (n - 1) = 2 := by omega
    exact ⟨⟨d, [2], 2⟩, by simp [leave], rfl, by rw [h1]; rfl, by rw [h2]⟩

theorem arrive_choice (d n : Nat) :
    ∃ m ∈ arrive d, m.dim = d ∧ m.sources.contains (min 2 n) = true ∧ m.target = min 2 (n + 1) := by
  have : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  rcases this with h | h | h
  · exact ⟨⟨d, [0], 1⟩, by simp [arrive], rfl, by subst h; rfl, by subst h; rfl⟩
  · exact ⟨⟨d, [1, 2], 2⟩, by simp [arrive], rfl, by subst h; rfl, by subst h; rfl⟩
  · have h1 : min 2 n = 2 := by omega
    have h2 : min 2 (n + 1) = 2 := by omega
    exact ⟨⟨d, [1, 2], 2⟩, by simp [arrive], rfl, by rw [h1]; rfl, by rw [h2]⟩

theorem block_append (L : ListLayout) (xs : List (List Nat)) (z : List Nat) (s : Nat)
    (hz : L.tagOf z = s) (hpos : s < L.tags) :
    ∃ m ∈ arrive (L.base + s), m.dim = L.base + s ∧ m.sources.contains (min 2 (cnt L xs s)) = true ∧
      (block L xs).set s m.target = block L (xs ++ [z]) := by
  obtain ⟨m, hm, hd, hs, ht⟩ := arrive_choice (L.base + s) (cnt L xs s)
  refine ⟨m, hm, hd, hs, block_eq_of L _ _ (by simp [block_length]) ?_⟩
  intro j hj
  rw [getD_set, block_getD L xs j hj, block_length, cnt_append, hz, ht]
  by_cases h0 : s = j
  · subst h0; simp [hpos]
  · simp [h0]

theorem block_remove (L : ListLayout) (xs : List (List Nat)) (i : Nat) (h : i < xs.length)
    (hs : L.tagOf xs[i] < L.tags) :
    ∃ m ∈ leave (L.base + L.tagOf xs[i]), m.dim = L.base + L.tagOf xs[i] ∧
      m.sources.contains (min 2 (cnt L xs (L.tagOf xs[i]))) = true ∧
      (block L xs).set (L.tagOf xs[i]) m.target = block L (xs.eraseIdx i) := by
  obtain ⟨m, hm, hd, hsrc, ht⟩ := leave_choice (L.base + L.tagOf xs[i]) _ (cnt_pos L xs i h)
  refine ⟨m, hm, hd, hsrc, block_eq_of L _ _ (by simp [block_length]) ?_⟩
  intro j hj
  have he := cnt_eraseIdx L j xs i h
  rw [getD_set, block_getD L xs j hj, block_length, ht]
  by_cases h0 : L.tagOf xs[i] = j
  · subst h0; simp only [hs, and_self, if_true] at he ⊢; omega
  · simp only [h0, false_and, if_false] at he ⊢; omega

theorem block_set_eq (L : ListLayout) (xs : List (List Nat)) (p : Nat) (h : p < xs.length)
    (y : List Nat) (hy : L.tagOf y = L.tagOf xs[p]) : block L (xs.set p y) = block L xs := by
  refine (block_eq_of L _ _ (block_length _ _) ?_).symm
  intro j hj
  rw [block_getD L xs j hj]
  have := cnt_set L j y xs p h
  rw [hy] at this
  omega

theorem block_set_ne (L : ListLayout) (xs : List (List Nat)) (p : Nat) (h : p < xs.length)
    (y : List Nat) (hne : L.tagOf y ≠ L.tagOf xs[p]) (hs : L.tagOf xs[p] < L.tags)
    (hu : L.tagOf y < L.tags) :
    ∃ m1 ∈ leave (L.base + L.tagOf xs[p]), ∃ m2 ∈ arrive (L.base + L.tagOf y),
      m1.dim = L.base + L.tagOf xs[p] ∧ m2.dim = L.base + L.tagOf y ∧
      m1.sources.contains (min 2 (cnt L xs (L.tagOf xs[p]))) = true ∧
      m2.sources.contains (min 2 (cnt L xs (L.tagOf y))) = true ∧
      ((block L xs).set (L.tagOf xs[p]) m1.target).set (L.tagOf y) m2.target =
        block L (xs.set p y) := by
  obtain ⟨m1, hm1, hd1, hs1, ht1⟩ := leave_choice (L.base + L.tagOf xs[p]) _ (cnt_pos L xs p h)
  obtain ⟨m2, hm2, hd2, hs2, ht2⟩ := arrive_choice (L.base + L.tagOf y) (cnt L xs (L.tagOf y))
  refine ⟨m1, hm1, m2, hm2, hd1, hd2, hs1, hs2, block_eq_of L _ _ (by simp [block_length]) ?_⟩
  intro j hj
  have he := cnt_set L j y xs p h
  rw [getD_set, getD_set, block_getD L xs j hj, List.length_set, block_length, ht1, ht2]
  by_cases h1 : L.tagOf y = j
  · subst h1
    have : ¬ (L.tagOf xs[p] = L.tagOf y) := fun h => hne h.symm
    simp only [hu, and_self, if_true, this, if_false] at he ⊢; omega
  · by_cases h2 : L.tagOf xs[p] = j
    · subst h2; simp only [h1, false_and, if_false, hs, and_self, if_true] at he ⊢; omega
    · simp only [h1, h2, false_and, if_false] at he ⊢; omega

/-! ## Firing moves on one block of the abstract state -/

theorem assemble_fold (lists : List (List Nat)) (ss : List (List (List Nat))) (base : Nat)
    (pre : List Nat) (l : Nat)
    (L : ListLayout) (hp : pre.length = base) (hL : (layoutFrom base lists ss)[l]? = some L) :
    ∀ (ms : List Move) (g : Nat → ListLayout → List Nat),
      (∀ i L', (g i L').length = L'.tags) →
      (∀ m ∈ ms, ∃ tag, tag < L.tags ∧ m.dim = L.base + tag) →
      ms.foldl (fun σ m => σ.set m.dim m.target) (pre ++ assemble (layoutFrom base lists ss) 0 g) =
        pre ++ assemble (layoutFrom base lists ss) 0 (fun i L' =>
          if i = l then ms.foldl (fun b m => b.set (m.dim - L.base) m.target) (g i L') else g i L')
  | [], g, _, _ => by simp
  | m :: ms, g, hg, hms => by
    obtain ⟨tag, htag, hd⟩ := hms m (by simp)
    simp only [List.foldl_cons, hd, Nat.add_sub_cancel_left]
    rw [assemble_set lists ss base 0 pre g l L tag m.target hp hg hL htag]
    rw [assemble_fold lists ss base pre l L hp hL ms _
      (fun i L' => by show (if i = 0 + l then _ else _ : List Nat).length = _; split <;> simp [hg])
      (fun m' hm' => hms m' (by simp [hm']))]
    congr 2
    funext i L'
    by_cases hi : i = l <;> simp [hi]

theorem alpha_fold (e : LAggregate) (V : TState) (hV : V.tags.length = e.dims.length) (l : Nat)
    (L : ListLayout) (hL : e.layout[l]? = some L) (items : List (List Nat)) (ms : List Move)
    (hms : ∀ m ∈ ms, ∃ tag, tag < L.tags ∧ m.dim = L.base + tag)
    (hfold : ms.foldl (fun b m => b.set (m.dim - L.base) m.target) (block L (V.lists l)) =
      block L items) :
    ms.foldl (fun σ m => σ.set m.dim m.target) (V.alpha e) = (V.setList l items).alpha e := by
  rw [alpha_eq, alpha_eq, LAggregate.layout,
    assemble_fold e.lists e.lineStarts e.dims.length V.tags l L hV hL ms _
      (fun _ _ => block_length _ _) hms]
  congr 1
  apply assemble_congr
  intro i L' hi
  simp only [Nat.zero_add]
  by_cases hil : i = l
  · subst hil
    have : L' = L := by
      have h1 : e.layout[i]? = some L' := hi
      rw [hL] at h1; exact (Option.some.inj h1).symm
    subst this
    simp [hfold, TState.setList]
  · simp [hil, TState.setList]

theorem alpha_setTag (e : LAggregate) (V : TState) (d v : Nat) (h : d < V.tags.length) :
    (V.setTag d v).alpha e = (V.alpha e).set d v := by
  rw [alpha_eq, alpha_eq, List.set_append_left _ _ h]; rfl

/-! ## `for each`: the body on tags -/

theorem cond_variant (e : LAggregate) (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) (t : TState) :
    ∀ (c : LExpr), c.WfIn e (some L.sizes) →
      ∃ p ∈ condVariants c, (∀ a ∈ p.1, a.evalT t none = true) ∧
        ∀ (o : LExpr → Bool) before, Within L.sizes before →
          (c.fill o).evalT t (some before) = evalLine L (L.tagOf before) (p.2.fill o)
  | .is d ss, _ => by
    cases hv : (LExpr.is d ss).evalT t none with
    | true =>
      refine ⟨([.is d ss], .lit true), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hv
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
    | false =>
      refine ⟨([.not (.is d ss)], .lit false), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha
        simp only [LExpr.evalT] at hv ⊢; rw [hv]; rfl
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
  | .all l d ss, _ => by
    cases hv : (LExpr.all l d ss).evalT t none with
    | true =>
      refine ⟨([.all l d ss], .lit true), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hv
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
    | false =>
      refine ⟨([.not (.all l d ss)], .lit false), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha
        simp only [LExpr.evalT] at hv ⊢; rw [hv]; rfl
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
  | .any l d ss, _ => by
    cases hv : (LExpr.any l d ss).evalT t none with
    | true =>
      refine ⟨([.any l d ss], .lit true), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hv
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
    | false =>
      refine ⟨([.not (.any l d ss)], .lit false), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha
        simp only [LExpr.evalT] at hv ⊢; rw [hv]; rfl
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
  | .each l q, _ => by
    cases hv : (LExpr.each l q).evalT t none with
    | true =>
      refine ⟨([.each l q], .lit true), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hv
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
    | false =>
      refine ⟨([.not (.each l q)], .lit false), by simp [condVariants], ?_, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha
        simp only [LExpr.evalT] at hv ⊢; rw [hv]; rfl
      · intro o before _; simp only [LExpr.fill, LExpr.evalT, evalLine] at hv ⊢; exact hv
  | .line d ss, h => by
    obtain ⟨sizes, hs, n, hn, -⟩ := h
    have hs' : L.sizes = sizes := by simpa using hs
    subst hs'
    have hd : d < L.sizes.length := (List.getElem?_eq_some_iff.1 hn).1
    refine ⟨([], .line d ss), by simp [condVariants], (by intro a ha; cases ha), ?_⟩
    intro o before hb
    simp only [LExpr.fill, LExpr.evalT, evalLine]
    rw [digit_tagOf L before hb d hd hpos]
  | .sub a l d ss, _ => by
    refine ⟨([], .sub a l d ss), by simp [condVariants], (by intro x hx; cases hx), ?_⟩
    intro o before _
    simp only [LExpr.fill, LExpr.evalT, evalLine]
  | .data l p, _ => by
    refine ⟨([], .data l p), by simp [condVariants], (by intro x hx; cases hx), ?_⟩
    intro o before _
    simp only [LExpr.fill, LExpr.evalT, evalLine]
  | .lit b, _ =>
    ⟨([], .lit b), by simp [condVariants], (by intro a ha; cases ha),
      fun _ _ _ => by simp only [LExpr.fill, LExpr.evalT, evalLine]⟩
  | .not x, h => by
    obtain ⟨p, hp, h1, h2⟩ := cond_variant e L hpos t x h
    refine ⟨(p.1, .not p.2), ?_, h1, ?_⟩
    · simp only [condVariants, List.mem_map]; exact ⟨p, hp, rfl⟩
    · intro o before hb; simp only [LExpr.fill, LExpr.evalT, evalLine]; rw [h2 o before hb]
  | .and x y, h => by
    obtain ⟨p, hp, h1, h2⟩ := cond_variant e L hpos t x h.1
    obtain ⟨q, hq, h3, h4⟩ := cond_variant e L hpos t y h.2
    refine ⟨(p.1 ++ q.1, .and p.2 q.2), ?_, ?_, ?_⟩
    · simp only [condVariants, List.mem_flatMap, List.mem_map]; exact ⟨p, hp, q, hq, rfl⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · exact h3 a ha
    · intro o before hb
      simp only [LExpr.fill, LExpr.evalT, evalLine]; rw [h2 o before hb, h4 o before hb]
  | .or x y, h => by
    obtain ⟨p, hp, h1, h2⟩ := cond_variant e L hpos t x h.1
    obtain ⟨q, hq, h3, h4⟩ := cond_variant e L hpos t y h.2
    refine ⟨(p.1 ++ q.1, .or p.2 q.2), ?_, ?_, ?_⟩
    · simp only [condVariants, List.mem_flatMap, List.mem_map]; exact ⟨p, hp, q, hq, rfl⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · exact h3 a ha
    · intro o before hb
      simp only [LExpr.fill, LExpr.evalT, evalLine]; rw [h2 o before hb, h4 o before hb]

/-- What a chosen variant of a `for each` body must do, for every value of
the `sub` atoms (`o`). -/
def VariantOk (L : ListLayout)
    (run : (LExpr → Bool) → List Nat → List Nat → Option (List Nat))
    (runT : (LExpr → Bool) → Nat → Nat → Option Nat) : Prop :=
  ∀ o before cur, Within L.sizes before → Within L.sizes cur →
    (run o before cur).map L.tagOf = runT o (L.tagOf before) (L.tagOf cur) ∧
    ∀ r, run o before cur = some r → Within L.sizes r

mutual
theorem stmt_variant (e : LAggregate) (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) (t : TState) :
    ∀ (s : Stmt), s.WfIn e (some L.sizes) →
      ∃ p ∈ stmtVariants s, (∀ a ∈ p.1, a.evalT t none = true) ∧
        VariantOk L (fun o before cur => eachStmt t before o s cur)
          (fun o tag cur => runStmt L tag o p.2 cur)
  | .move m, h => by
    simp only [Stmt.WfIn] at h
    obtain ⟨n, hn, htn, -⟩ := h
    obtain ⟨hd, hn'⟩ := List.getElem?_eq_some_iff.1 hn
    subst hn'
    refine ⟨([], .move m), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur hb hc
    simp only [eachStmt, runStmt]
    rw [digit_tagOf L before hb m.dim hd hpos]
    split
    · refine ⟨by simp [withDigit_tagOf L cur hc m.dim m.target hd hpos htn], ?_⟩
      intro r hr; simp only [Option.some.injEq] at hr; subst hr
      exact within_set _ _ _ _ hd hc htn
    · refine ⟨rfl, ?_⟩
      intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc
  | .ite c thn els, h => by
    simp only [Stmt.WfIn] at h
    obtain ⟨pc, hpc, hc1, hc2⟩ := cond_variant e L hpos t c h.1
    obtain ⟨pa, hpa, ha1, ha2⟩ := body_variant e L hpos t thn h.2.1
    obtain ⟨pb, hpb, hb1, hb2⟩ := body_variant e L hpos t els h.2.2
    refine ⟨(pc.1 ++ pa.1 ++ pb.1, .ite pc.2 pa.2 pb.2), ?_, ?_, ?_⟩
    · simp only [stmtVariants, List.mem_flatMap, List.mem_map]
      exact ⟨pc, hpc, pa, hpa, pb, hpb, rfl⟩
    · intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact hc1 a ha
      · exact ha1 a ha
      · exact hb1 a ha
    · intro o before cur hb hc
      simp only [eachStmt, runStmt]
      rw [hc2 o before hb]
      split
      · exact ha2 o before cur hb hc
      · exact hb2 o before cur hb hc
  | .fail n, _ => by
    refine ⟨([], .fail n), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ _
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; cases hr⟩
  | .call k, _ => by
    refine ⟨([], .call k), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | .line l d ss tg, _ => by
    refine ⟨([], .line l d ss tg), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | .touch l, _ => by
    refine ⟨([], .touch l), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | .append l, _ => by
    refine ⟨([], .append l), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | .remove l, _ => by
    refine ⟨([], .remove l), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | .forEach l body, _ => by
    refine ⟨([], .forEach l body), by simp [stmtVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachStmt, runStmt]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩

theorem body_variant (e : LAggregate) (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) (t : TState) :
    ∀ (body : List Stmt), Stmt.AllWfIn e (some L.sizes) body →
      ∃ p ∈ bodyVariants body, (∀ a ∈ p.1, a.evalT t none = true) ∧
        VariantOk L (fun o before cur => eachBody t before o body cur)
          (fun o tag cur => runBody L tag o p.2 cur)
  | [], _ => by
    refine ⟨([], []), by simp [bodyVariants], (by intro a ha; cases ha), ?_⟩
    intro o before cur _ hc
    simp only [eachBody, runBody]
    exact ⟨rfl, by intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact hc⟩
  | s :: rest, h => by
    simp only [Stmt.AllWfIn] at h
    obtain ⟨ps, hps, hs1, hs2⟩ := stmt_variant e L hpos t s h.1
    obtain ⟨pr, hpr, hr1, hr2⟩ := body_variant e L hpos t rest h.2
    refine ⟨(ps.1 ++ pr.1, ps.2 :: pr.2), ?_, ?_, ?_⟩
    · simp only [bodyVariants, List.mem_flatMap, List.mem_map]; exact ⟨ps, hps, pr, hpr, rfl⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hs1 a ha
      · exact hr1 a ha
    · intro o before cur hb hc
      have hstep : (eachStmt t before o s cur).map L.tagOf =
            runStmt L (L.tagOf before) o ps.2 (L.tagOf cur) ∧
          ∀ r, eachStmt t before o s cur = some r → Within L.sizes r := hs2 o before cur hb hc
      simp only [eachBody, runBody]
      cases heq : eachStmt t before o s cur with
      | none =>
        rw [heq] at hstep
        simp only [Option.map_none] at hstep
        rw [← hstep.1]
        exact ⟨rfl, by intro r hr; cases hr⟩
      | some next =>
        rw [heq] at hstep
        simp only [Option.map_some] at hstep
        rw [← hstep.1]
        exact hr2 o before next hb (hstep.2 next rfl)
end

/-- A `for each` over a whole list on tags: every entity, with the values of
its `sub` atoms, is one **class** (its tag, and what the body makes of it);
the tags after are what the classes say. -/
theorem eachAll_tags (L : ListLayout) (t : TState) (body pure : List Stmt)
    (hv : VariantOk L (fun o before cur => eachBody t before o body cur)
      (fun o tag cur => runBody L tag o pure cur)) :
    ∀ (O : Nat → LExpr → Bool) (xs items : List (List Nat)), (∀ x ∈ xs, Within L.sizes x) →
      eachAll t body O xs = some items →
      ∃ Cs : List (Nat × Option Nat), Cs.map (·.1) = xs.map L.tagOf ∧
        items.map L.tagOf = Cs.map (fun c => c.2.getD c.1) ∧
        (∀ c ∈ Cs, c.2.isSome ∧ ∃ o, runBody L c.1 o pure c.1 = c.2) ∧
        ∀ y ∈ items, Within L.sizes y
  | _, [], items, _, h => by
    simp only [eachAll, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, rfl, by simp, by simp⟩
  | O, x :: xs, items, hx, h => by
    have hxw := hx x (by simp)
    have hstep : (eachBody t x (O 0) body x).map L.tagOf =
          runBody L (L.tagOf x) (O 0) pure (L.tagOf x) ∧
        ∀ r, eachBody t x (O 0) body x = some r → Within L.sizes r := hv (O 0) x x hxw hxw
    simp only [eachAll] at h
    cases h1 : eachBody t x (O 0) body x with
    | none => rw [h1] at h; cases h
    | some x' =>
      rw [h1] at h hstep
      simp only [Option.map_some] at hstep
      cases h2 : eachAll t body (fun i => O (i + 1)) xs with
      | none => rw [h2] at h; cases h
      | some rest =>
        rw [h2] at h
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨Cs, ih1, ih2, ih3, ih4⟩ := eachAll_tags L t body pure hv (fun i => O (i + 1)) xs
          rest (fun y hy => hx y (by simp [hy])) h2
        refine ⟨(L.tagOf x, some (L.tagOf x')) :: Cs, ?_, ?_, ?_, ?_⟩
        · simp [ih1]
        · simp [ih2]
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨rfl, O 0, hstep.1.symm⟩
          · exact ih3 c hc
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hstep.2 _ rfl
          · exact ih4 y hy

/-! ## `for each`: the values of the `sub` atoms that matter -/

theorem mem_firsts {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ firsts l ↔ x ∈ l
  | [], x => by simp [firsts]
  | y :: l, x => by
    simp only [firsts, List.mem_cons, List.mem_filter, mem_firsts l x]
    by_cases h : x = y
    · subst h; simp
    · simp [h]

theorem nodup_firsts {α : Type} [DecidableEq α] : ∀ (l : List α), (firsts l).Nodup
  | [] => by simp [firsts]
  | y :: l => by
    simp only [firsts, List.nodup_cons, List.mem_filter]
    refine ⟨by simp, (nodup_firsts l).filter _⟩

theorem fill_congr (o o' : LExpr → Bool) : ∀ (c : LExpr), (∀ x ∈ c.subs, o x = o' x) →
    c.fill o = c.fill o'
  | .sub a l d ss, h => by simp only [LExpr.fill]; rw [h _ (by simp [LExpr.subs])]
  | .data l p, h => by simp only [LExpr.fill]; rw [h _ (by simp [LExpr.subs])]
  | .value k, h => by simp only [LExpr.fill]; rw [h _ (by simp [LExpr.subs])]
  | .not x, h => by simp only [LExpr.fill]; rw [fill_congr o o' x (by simpa [LExpr.subs] using h)]
  | .and x y, h => by
    simp only [LExpr.subs, List.mem_append] at h
    simp only [LExpr.fill]
    rw [fill_congr o o' x (fun z hz => h z (.inl hz)), fill_congr o o' y (fun z hz => h z (.inr hz))]
  | .or x y, h => by
    simp only [LExpr.subs, List.mem_append] at h
    simp only [LExpr.fill]
    rw [fill_congr o o' x (fun z hz => h z (.inl hz)), fill_congr o o' y (fun z hz => h z (.inr hz))]
  | .is _ _, _ => rfl
  | .lit _, _ => rfl
  | .all _ _ _, _ => rfl
  | .any _ _ _, _ => rfl
  | .each _ _, _ => rfl
  | .line _ _, _ => rfl

mutual
theorem runStmt_congr (L : ListLayout) (tag : Nat) (o o' : LExpr → Bool) :
    ∀ (s : Stmt) (cur : Nat), (∀ x ∈ stmtSubs s, o x = o' x) →
      runStmt L tag o s cur = runStmt L tag o' s cur
  | .ite c thn els, cur, h => by
    simp only [stmtSubs, List.mem_append] at h
    simp only [runStmt]
    rw [fill_congr o o' c (fun x hx => h x (.inl (.inl hx))),
      runBody_congr L tag o o' thn cur (fun x hx => h x (.inl (.inr hx))),
      runBody_congr L tag o o' els cur (fun x hx => h x (.inr hx))]
  | .move _, _, _ => rfl
  | .call _, _, _ => rfl
  | .line _ _ _ _, _, _ => rfl
  | .touch _, _, _ => rfl
  | .append _, _, _ => rfl
  | .remove _, _, _ => rfl
  | .forEach _ _, _, _ => rfl
  | .fail _, _, _ => rfl

theorem runBody_congr (L : ListLayout) (tag : Nat) (o o' : LExpr → Bool) :
    ∀ (body : List Stmt) (cur : Nat), (∀ x ∈ bodySubs body, o x = o' x) →
      runBody L tag o body cur = runBody L tag o' body cur
  | [], _, _ => rfl
  | s :: rest, cur, h => by
    simp only [bodySubs, List.mem_append] at h
    simp only [runBody]
    rw [runStmt_congr L tag o o' s cur (fun x hx => h x (.inl hx))]
    cases runStmt L tag o' s cur with
    | none => rfl
    | some next => exact runBody_congr L tag o o' rest next (fun x hx => h x (.inr hx))
end

theorem oracles_cover : ∀ (atoms : List LExpr) (o : LExpr → Bool),
    ∃ v ∈ oracles atoms, ∀ x ∈ atoms, v x = o x
  | [], o => ⟨fun _ => false, by simp [oracles], by simp⟩
  | a :: rest, o => by
    obtain ⟨v, hv, hagree⟩ := oracles_cover rest o
    let w : LExpr → Bool := fun e => if e = a then o a else v e
    refine ⟨w, ?_, ?_⟩
    · simp only [oracles, List.mem_flatMap]
      refine ⟨v, hv, ?_⟩
      cases ho : o a with
      | false => simp [w, ho]
      | true => simp [w, ho]
    · intro x hx
      simp only [w]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [hxa, if_false]
        exact hagree x ((List.mem_cons.1 hx).resolve_left hxa)

/-- What the body makes of an entity, for any values of its `sub` atoms, is
one of the outcomes of its tag. -/
theorem mem_eachOutcomes (L : ListLayout) (pure : List Stmt) (tag : Nat) (o : LExpr → Bool) :
    runBody L tag o pure tag ∈ eachOutcomes L pure tag := by
  obtain ⟨v, hv, hagree⟩ := oracles_cover (firsts (bodySubs pure)) o
  have hsame : runBody L tag v pure tag = runBody L tag o pure tag :=
    runBody_congr L tag v o pure tag fun x hx => hagree x ((mem_firsts _ x).2 hx)
  unfold eachOutcomes
  rw [mem_firsts, List.mem_map]
  exact ⟨v, hv, hsame⟩

/-! ## `for each`: sums of counts over classes -/

theorem sumBy_cons {β : Type} (u : β) (L : List β) (h : β → Nat) :
    Owned.sumBy (u :: L) h = h u + Owned.sumBy L h := rfl

theorem sumBy_congr {β : Type} (L : List β) (g h : β → Nat) (hgh : ∀ u ∈ L, g u = h u) :
    Owned.sumBy L g = Owned.sumBy L h := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [sumBy_cons, sumBy_cons, hgh u (by simp), ih (fun v hv => hgh v (by simp [hv]))]

theorem cap_sum {β : Type} (c : β → Nat) : ∀ (L : List β) (a : Nat),
    min 2 (a + Owned.sumBy L c) = min 2 (min 2 a + Owned.sumBy L (fun u => min 2 (c u)))
  | [], a => by simp [Owned.sumBy]
  | u :: L, a => by
    rw [sumBy_cons, sumBy_cons]
    have h1 := cap_sum c L (a + c u)
    have h2 := cap_sum (fun u => min 2 (c u)) L (min 2 a + min 2 (c u))
    have h3 : (fun u => min 2 (min 2 (c u))) = fun u => min 2 (c u) := by funext u; omega
    rw [h3] at h2
    rw [← Nat.add_assoc, h1, ← Nat.add_assoc, h2]
    omega

theorem cap_sumBy' {β : Type} (L : List β) (c : β → Nat) :
    min 2 (Owned.sumBy L c) = min 2 (Owned.sumBy L (fun u => min 2 (c u))) := by
  have := cap_sum c L 0
  simpa using this

/-- Counting the elements of `Cs` that satisfy `P`, class by class, over a
list `D` of distinct classes that holds every such element. -/
theorem count_classes {β : Type} [DecidableEq β] (D : List β) (hD : D.Nodup) (P : β → Bool) :
    ∀ (Cs : List β), (∀ c ∈ Cs, P c = true → c ∈ D) →
      (Cs.filter P).length = Owned.sumBy (D.filter P) (fun c => Cs.count c)
  | [], _ => by simp [Owned.sumBy_zero]
  | x :: Cs, h => by
    have ih := count_classes D hD P Cs (fun c hc => h c (by simp [hc]))
    simp only [List.count_cons]
    have hfun : (fun c => Cs.count c + if (x == c) = true then 1 else 0)
        = (fun c => Cs.count c + if x = c then 1 else 0) := by
      funext c; simp
    rw [hfun, Owned.sumBy_add, Owned.sumBy_indicator, Owned.count_filter_eq, ← ih]
    by_cases hp : P x = true
    · rw [List.filter_cons_of_pos hp, if_pos hp,
        Owned.count_univ D hD x (h x (by simp) hp)]
      simp
    · rw [List.filter_cons_of_neg hp, if_neg hp]
      simp

theorem zip_map_sum {β : Type} (P : β → Bool) (f : β → Nat) : ∀ (D : List β),
    (((D.zip (D.map f)).filter fun x => P x.1).map (·.2)).sum = Owned.sumBy (D.filter P) f
  | [] => rfl
  | c :: D => by
    have ih := zip_map_sum P f D
    by_cases hp : P c = true
    · simp [List.filter_cons, hp, sumBy_cons, ih]
    · simp [List.filter_cons, hp, ih]

theorem fold_set_val (val : Nat → Nat) (j : Nat) : ∀ (ks : List Nat) (b : List Nat),
    (ks.foldl (fun b k => b.set k (val k)) b).getD j 0 =
      if j ∈ ks ∧ j < b.length then val j else b.getD j 0
  | [], b => by simp
  | k :: ks, b => by
    rw [List.foldl_cons, fold_set_val val j ks, getD_set, List.length_set]
    by_cases hk : k = j
    · subst hk
      by_cases hl : k < b.length
      · simp [hl]
      · simp [hl, List.getD_eq_getElem?_getD]
    · have : ¬ (j = k) := fun h => hk h.symm
      simp [hk, this]

theorem fold_set_length (val : Nat → Nat) : ∀ (ks : List Nat) (b : List Nat),
    (ks.foldl (fun b k => b.set k (val k)) b).length = b.length
  | [], _ => rfl
  | k :: ks, b => by rw [List.foldl_cons, fold_set_length val ks]; simp

theorem cnt_eq_count (L : ListLayout) (xs : List (List Nat)) (j : Nat) :
    cnt L xs j = (xs.map L.tagOf).count j := by
  simp [cnt, List.count, List.countP_map, Function.comp_def]

theorem nodup_eachCounted (L : ListLayout) (pure : List Stmt) :
    (eachCounted L pure).Nodup := by
  unfold eachCounted List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun t _ => ?_, ?_⟩
  · have h : (eachOutcomes L pure t).Nodup := by unfold eachOutcomes; exact nodup_firsts _
    exact List.Pairwise.map _ (fun a b hab e => hab (by simpa using e)) h
  · unfold eachTouched
    refine List.Pairwise.filter _ ?_
    refine List.Pairwise.imp ?_ List.nodup_range
    intro a b hab x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨o, -, rfl⟩ := hx
    obtain ⟨o', -, rfl⟩ := hy
    simp only [Prod.mk.injEq] at hxy
    exact hab hxy.1

theorem mem_eachCounted (L : ListLayout) (pure : List Stmt) (c : Nat × Option Nat) :
    c ∈ eachCounted L pure ↔ c.1 ∈ eachTouched L pure ∧ c.2 ∈ eachOutcomes L pure c.1 := by
  unfold eachCounted
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t, ht, o, ho, rfl⟩; exact ⟨ht, ho⟩
  · intro h; exact ⟨c.1, h.1, c.2, h.2, rfl⟩

/-! ## `for each`: the piece that matches a run -/

theorem eachPieces_some (lay : List ListLayout) (l : Nat) (L : ListLayout) (body : List Stmt)
    (h : lay[l]? = some L) :
    eachPieces lay l body = (bodyVariants body).flatMap fun p =>
      ((vectors (eachCounted L p.2).length).filter fun counts =>
        !eachFails L p.2 counts).map (eachPiece lay L p.1 p.2) := by
  unfold eachPieces; rw [h]

theorem each_block (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (l : Nat)
    (L : ListLayout) (hL : e.layout[l]? = some L) (body : List Stmt)
    (hbody : Stmt.AllWfIn e (some L.sizes) body) (O : Nat → LExpr → Bool)
    (items : List (List Nat))
    (hall : eachAll t body O (t.lists l) = some items) :
    ∃ p ∈ eachPieces e.layout l body,
      (∀ g ∈ p.guards, g.eval (t.alpha e) = true) ∧
      (∀ m ∈ p.moves, m.sources.contains ((t.alpha e).getD m.dim 0) = true) ∧
      (∀ m ∈ p.moves, ∃ tag, tag < L.tags ∧ m.dim = L.base + tag) ∧
      p.moves.foldl (fun b m => b.set (m.dim - L.base) m.target) (block L (t.lists l)) =
        block L items := by
  have hpos := layout_pos e hw l L hL
  have hlen := wf_tags_length e t ht
  obtain ⟨⟨atoms, pure⟩, hvar, hatoms, hok⟩ := body_variant e L hpos t body hbody
  have hwl := wf_line e t ht l L hL
  obtain ⟨Cs, hbefore, hafter, hcls, hwi⟩ := eachAll_tags L t body pure hok O _ items hwl hall
  -- every class of the run: a tag below `L.tags`, one of its outcomes, not `fail`
  have hCs : ∀ c ∈ Cs, c.1 < L.tags ∧ c.2 ∈ eachOutcomes L pure c.1 ∧ c.2.isSome := by
    intro c hc
    obtain ⟨hsome, o, ho⟩ := hcls c hc
    refine ⟨?_, ?_, hsome⟩
    · have : c.1 ∈ Cs.map (·.1) := List.mem_map.2 ⟨c, hc, rfl⟩
      rw [hbefore] at this
      obtain ⟨y, hy, hyc⟩ := List.mem_map.1 this
      rw [← hyc]; exact tagOf_lt L y (hwl y hy)
    · rw [← ho]; exact mem_eachOutcomes L pure c.1 o
  have hcov : ∀ c ∈ Cs, c.1 ∈ eachTouched L pure → c ∈ eachCounted L pure := by
    intro c hc hT
    exact (mem_eachCounted L pure c).2 ⟨hT, (hCs c hc).2.1⟩
  -- a class that moves its entity makes its tag touched, and the tag it
  -- moves to
  have hmoves : ∀ c ∈ Cs, ∀ v, c.2 = some v → v ≠ c.1 →
      c.1 ∈ eachTouched L pure ∧ v ∈ eachTouched L pure := by
    intro c hc v hv hne
    have hlt := (hCs c hc).1
    have hmv : eachMoves L pure c.1 = true := by
      unfold eachMoves
      rw [List.any_eq_true]
      refine ⟨c.2, (hCs c hc).2.1, ?_⟩
      rw [hv]; simpa using hne
    have hvlt : v < L.tags := by
      have : (c.2.getD c.1) ∈ items.map L.tagOf := by
        rw [hafter]; exact List.mem_map.2 ⟨c, hc, rfl⟩
      obtain ⟨y, hy, hyv⟩ := List.mem_map.1 this
      rw [hv] at hyv; simp only [Option.getD_some] at hyv
      rw [← hyv]; exact tagOf_lt L y (hwi y hy)
    refine ⟨?_, ?_⟩
    · unfold eachTouched
      exact List.mem_filter.2 ⟨List.mem_range.2 hlt, by simp [hmv]⟩
    · unfold eachTouched
      refine List.mem_filter.2 ⟨List.mem_range.2 hvlt, ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      refine Or.inr ⟨c.1, hlt, hmv, c.2, (hCs c hc).2.1, ?_⟩
      rw [hv]; simp [Ne.symm hne]
  -- the counts of the classes
  let f : Nat × Option Nat → Nat := fun c => min 2 (@List.count _ instBEqOfDecidableEq c Cs)
  let counts := (eachCounted L pure).map f
  have hzip : ∀ (D : List (Nat × Option Nat)), D.zip (D.map f) = D.map fun c => (c, f c) := by
    intro D; induction D with
    | nil => rfl
    | cons c D ih => simp [ih]
  have hcounts : counts ∈ vectors (eachCounted L pure).length := by
    have := mem_vectors counts (by
      intro c hc
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hc
      simp only [f]; omega)
    simpa [counts] using this
  have hnofail : eachFails L pure counts = false := by
    unfold eachFails
    rw [List.any_eq_false]
    intro x hx
    simp only [counts, hzip, List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnone, hpos⟩, -⟩ := h
    simp only [f] at hpos
    have : 0 < @List.count _ instBEqOfDecidableEq c Cs := by omega
    have hc : c ∈ Cs := (@List.count_pos_iff _ instBEqOfDecidableEq _ c Cs).1 this
    have := (hCs c hc).2.2
    rw [Option.isNone_iff_eq_none.1 hnone] at this
    cases this
  have hcount_map : ∀ (g : Nat × Option Nat → Nat) (u : Nat),
      (Cs.map g).count u = (Cs.filter fun c => g c == u).length := by
    intro g u
    rw [List.count_eq_countP, List.countP_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have hD := nodup_eachCounted L pure
  -- the entities of a touched tag before, class by class
  have hbefore_cnt : ∀ u ∈ eachTouched L pure,
      cnt L (t.lists l) u = Owned.sumBy ((eachCounted L pure).filter fun c => c.1 == u)
        (fun c => @List.count _ instBEqOfDecidableEq c Cs) := by
    intro u hu
    rw [cnt_eq_count, ← hbefore, hcount_map]
    refine count_classes _ hD _ Cs (fun c hc hP => hcov c hc ?_)
    simp only [beq_iff_eq] at hP
    rw [hP]; exact hu
  -- and after
  have hafter_cnt : ∀ j ∈ eachTouched L pure,
      cnt L items j = Owned.sumBy ((eachCounted L pure).filter fun c => c.2.getD c.1 == j)
        (fun c => @List.count _ instBEqOfDecidableEq c Cs) := by
    intro j hj
    rw [cnt_eq_count, hafter, hcount_map]
    refine count_classes _ hD _ Cs (fun c hc hP => hcov c hc ?_)
    simp only [beq_iff_eq] at hP
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hCs c hc).2.2
    by_cases hne : v = c.1
    · rw [hv, hne] at hP; simp only [Option.getD_some] at hP; rw [hP]; exact hj
    · exact (hmoves c hc v hv hne).1
  -- an untouched tag keeps its entities
  have hsame_cnt : ∀ j, j ∉ eachTouched L pure → cnt L items j = cnt L (t.lists l) j := by
    intro j hj
    rw [cnt_eq_count, cnt_eq_count, hafter, ← hbefore, hcount_map, hcount_map]
    congr 1
    apply List.filter_congr
    intro c hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hCs c hc).2.2
    rw [hv]
    by_cases hne : v = c.1
    · simp [hne]
    · obtain ⟨h1, h2⟩ := hmoves c hc v hv hne
      have hvj : v ≠ j := fun e => hj (e ▸ h2)
      have hcj : c.1 ≠ j := fun e => hj (e ▸ h1)
      simp only [Option.getD_some, beq_false_of_ne hvj, beq_false_of_ne hcj]
  refine ⟨eachPiece e.layout L atoms pure counts, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eachPieces_some e.layout l L body hL]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨(atoms, pure), hvar, counts, ⟨hcounts, by simp [hnofail]⟩, rfl⟩
  · intro g hg
    simp only [eachPiece, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [lower_expr e hw a (bodyVariants_ok e _ body hbody _ hvar a ha) t ht]
      exact hatoms a ha
    · obtain ⟨hu1, hu2⟩ := List.mem_filter.1 hu
      have hu1' : u < L.tags := by simpa using hu1
      simp only [TagExpr.eval]
      rw [alpha_count e t hlen l L hL u hu1']
      have : (t.lists l).countP (fun states => L.tagOf states == u) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hxu
        have hxu' : L.tagOf x = u := by simpa using hxu
        have hmem : L.tagOf x ∈ Cs.map (·.1) := by
          rw [hbefore]; exact List.mem_map.2 ⟨x, hx, rfl⟩
        obtain ⟨c, hc, hc1⟩ := List.mem_map.1 hmem
        have h2 := (hCs c hc).2.1
        have h3 := (hCs c hc).2.2
        rw [hc1, hxu'] at h2
        rw [List.all_eq_true] at hu2
        have h4 := hu2 c.2 h2
        rw [Option.isNone_iff_eq_none] at h4
        rw [h4] at h3; cases h3
      rw [this]; rfl
  · intro m hm
    simp only [eachPiece, List.mem_map] at hm
    obtain ⟨u, hu, rfl⟩ := hm
    have hu' : u < L.tags := by simpa using (List.mem_filter.1 hu).1
    rw [alpha_count e t hlen l L hL u hu', show counts = (eachCounted L pure).map f from rfl,
      zip_map_sum (fun c => c.fst == u) f]
    simp only [f]
    rw [← cap_sumBy', ← hbefore_cnt u hu]
    simp [cnt]
  · intro m hm
    simp only [eachPiece, List.mem_map] at hm
    obtain ⟨u, hu, rfl⟩ := hm
    exact ⟨u, by simpa using (List.mem_filter.1 hu).1, rfl⟩
  · simp only [eachPiece, List.foldl_map, Nat.add_sub_cancel_left]
    apply block_eq_of L items _ (by rw [fold_set_length, block_length])
    intro j hj
    rw [fold_set_val, block_length, block_getD L _ j hj]
    by_cases hjT : j ∈ eachTouched L pure
    · rw [if_pos ⟨hjT, hj⟩, show counts = (eachCounted L pure).map f from rfl,
        zip_map_sum (fun c => c.snd.getD c.fst == j) f]
      simp only [f]
      rw [← cap_sumBy', ← hafter_cnt j hjT]
    · rw [if_neg (fun h => hjT h.1), hsame_cnt j hjT]

/-! ## Along a whole branch path -/

/-- The members by key applied to one entity, in path order. -/
def gfold (group : List (Nat × List Nat × Nat)) (x : List Nat) : List Nat :=
  group.foldl (fun x g => x.set g.1 g.2.2) x

/-- Owned list `l` after all members by key of the path. -/
def keyedFinal (t : TState) (pick : Nat → Nat) (path : List Leaf) (l : Nat) : List (List Nat) :=
  (t.lists l).set (pick l) (gfold (keyGroup l path) ((t.lists l).getD (pick l) []))

/-- The tag state the abstract state stands for after a prefix of the path:
the lists whose first member by key has passed already have their final
value, because the lowering handles those members together. -/
def view (t : TState) (pick : Nat → Nat) (path : List Leaf) (done : List Nat) (c : TState) :
    TState :=
  { tags := c.tags, lists := fun l => if l ∈ done then keyedFinal t pick path l else c.lists l }

def LeafFact (t : TState) (pick : Nat → Nat) : Leaf → Prop
  | .line l d ss _ =>
    pick l < (t.lists l).length ∧ ss.contains (((t.lists l).getD (pick l) []).getD d 0) = true
  | .touch l => pick l < (t.lists l).length
  | _ => True

theorem lrun_facts {σ0 : AbsState} {t : TState} {pick : Nat → Nat} {dims : Nat → List (List Nat)} :
    ∀ {p : List Leaf} {c c' : TState}, LRun σ0 t pick dims p c c' →
      ∀ leaf ∈ p, LeafFact t pick leaf
  | [], _, _, _, leaf, hl => by cases hl
  | _ :: _, _, _, h, leaf, hl => by
    cases h with
    | cons _ _ _ _ _ hs hr =>
      rcases List.mem_cons.1 hl with rfl | hl
      · cases hs with
        | require => trivial
        | move => trivial
        | line _ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
        | touch _ _ h1 => exact h1
        | append => trivial
        | remove => trivial
        | each => trivial
      · exact lrun_facts hr leaf hl

theorem keyGroup_append (l : Nat) (p q : List Leaf) :
    keyGroup l (p ++ q) = keyGroup l p ++ keyGroup l q := by
  simp [keyGroup, List.filterMap_append]

theorem keyGroup_nil (l : Nat) : ∀ (p : List Leaf), l ∉ p.flatMap Leaf.keyed → keyGroup l p = []
  | [], _ => rfl
  | leaf :: p, h => by
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    have ih := keyGroup_nil l p h.2
    have : keyGroup l (leaf :: p) = keyGroup l [leaf] ++ keyGroup l p := keyGroup_append l [leaf] p
    rw [this, ih, List.append_nil]
    cases leaf with
    | line l' d ss t =>
      have : l' ≠ l := by intro h'; subst h'; exact h.1 (by simp [Leaf.keyed])
      simp [keyGroup, this]
    | _ => simp [keyGroup]

theorem keyGroup_facts (t : TState) (pick : Nat → Nat) (l : Nat) (path : List Leaf)
    (hf : ∀ leaf ∈ path, LeafFact t pick leaf) :
    ∀ g ∈ keyGroup l path,
      g.2.1.contains (((t.lists l).getD (pick l) []).getD g.1 0) = true := by
  intro g hg
  simp only [keyGroup, List.mem_filterMap] at hg
  obtain ⟨leaf, hleaf, hg⟩ := hg
  have hfact := hf leaf hleaf
  cases leaf with
  | line l' d ss tg =>
    simp only at hg
    split at hg
    · next heq => subst heq; simp only [Option.some.injEq] at hg; subst hg; exact hfact.2
    · cases hg
  | _ => simp at hg

theorem gfold_tag (L : ListLayout) (hpos : ∀ n ∈ L.sizes, 0 < n) :
    ∀ (group : List (Nat × List Nat × Nat)) (x : List Nat), Within L.sizes x →
      (∀ g ∈ group, ∃ hd : g.1 < L.sizes.length, g.2.2 < L.sizes[g.1]) →
      Within L.sizes (gfold group x) ∧
        L.tagOf (gfold group x) =
          group.foldl (fun t (g : Nat × List Nat × Nat) => L.withDigit t g.1 g.2.2) (L.tagOf x)
  | [], x, hx, _ => ⟨hx, rfl⟩
  | g :: group, x, hx, h => by
    obtain ⟨hd, hv⟩ := h g (by simp)
    have ih := gfold_tag L hpos group (x.set g.1 g.2.2) (within_set _ _ _ _ hd hx hv)
      fun g' hg' => h g' (by simp [hg'])
    simp only [gfold, List.foldl_cons] at ih ⊢
    rw [withDigit_tagOf L x hx g.1 g.2.2 hd hpos hv]
    exact ih

theorem byKey_mem (lay : List ListLayout) (l : Nat) (L : ListLayout) (path : List Leaf)
    (hL : lay[l]? = some L) (s : Nat) (hs : s < L.tags)
    (hall : (keyGroup l path).all (fun g => g.2.1.contains (L.digit s g.1)) = true) :
    ((keyGroup l path).foldl (fun t g => L.withDigit t g.1 g.2.2) s = s →
        ({ guards := [.is (L.base + s) [1, 2]] } : Piece) ∈ byKey lay l path) ∧
      ((keyGroup l path).foldl (fun t g => L.withDigit t g.1 g.2.2) s ≠ s →
        ∀ m1 ∈ leave (L.base + s),
          ∀ m2 ∈ arrive (L.base + (keyGroup l path).foldl (fun t g => L.withDigit t g.1 g.2.2) s),
            ({ moves := [m1, m2] } : Piece) ∈ byKey lay l path) := by
  constructor
  · intro hu
    unfold byKey; rw [hL]
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨s, hs, ?_⟩
    split
    · split
      · simp
      · next hne => exact absurd hu hne
    · next hn => exact absurd hall hn
  · intro hu m1 hm1 m2 hm2
    unfold byKey; rw [hL]
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨s, hs, ?_⟩
    split
    · split
      · next heq => exact absurd heq hu
      · simp only [List.mem_flatMap, List.mem_map]
        exact ⟨m1, hm1, m2, hm2, rfl⟩
    · next hn => exact absurd hall hn

/-- What holds between the tag state `c` and the path after `pre`. -/
structure Inv (e : LAggregate) (t : TState) (pick : Nat → Nat) (path pre rest : List Leaf)
    (done : List Nat) (c : TState) : Prop where
  split : path = pre ++ rest
  done_iff : ∀ l, l ∈ done ↔ l ∈ pre.flatMap Leaf.keyed
  keyed : ∀ l, l ∉ path.flatMap Leaf.whole →
    c.lists l = (t.lists l).set (pick l) (gfold (keyGroup l pre) ((t.lists l).getD (pick l) []))
  whole : ∀ l ∈ rest.flatMap Leaf.whole, c.lists l = t.lists l
  tags : c.tags.length = e.dims.length

/-- A chosen piece is enabled on the abstract state before the step. -/
def En (σ0 : AbsState) (b : Piece) : Prop :=
  (∀ m ∈ b.moves, m.sources.contains (σ0.getD m.dim 0) = true) ∧ ∀ g ∈ b.guards, g.eval σ0 = true

theorem view_setList_of_not_done (t : TState) (pick : Nat → Nat) (path : List Leaf)
    (done : List Nat) (c : TState) (l : Nat) (items : List (List Nat)) (h : l ∉ done) :
    view t pick path done (c.setList l items) = (view t pick path done c).setList l items := by
  simp only [view, TState.setList]
  congr 1
  funext k
  by_cases hk : k = l
  · subst hk; simp [h]
  · simp [hk]

theorem view_setList_of_done (t : TState) (pick : Nat → Nat) (path : List Leaf)
    (done : List Nat) (c : TState) (l : Nat) (items : List (List Nat)) (h : l ∈ done) :
    view t pick path done (c.setList l items) = view t pick path done c := by
  simp only [view, TState.setList]
  congr 1
  funext k
  by_cases hk : k = l
  · subst hk; simp [h]
  · simp [hk]

theorem view_cons (t : TState) (pick : Nat → Nat) (path : List Leaf) (done : List Nat)
    (c mid : TState) (l : Nat) (htags : mid.tags = c.tags)
    (hother : ∀ k, k ≠ l → mid.lists k = c.lists k) :
    view t pick path (l :: done) mid =
      (view t pick path done c).setList l (keyedFinal t pick path l) := by
  simp only [view, TState.setList, htags]
  congr 1
  funext k
  by_cases hk : k = l
  · subst hk; simp
  · simp [hk, hother k hk]

theorem inv_next (e : LAggregate) (t : TState) (pick : Nat → Nat) (path pre rest : List Leaf)
    (leaf : Leaf) (done done' : List Nat) (c mid : TState)
    (hI : Inv e t pick path pre (leaf :: rest) done c)
    (hdone : ∀ k, k ∈ done' ↔ k ∈ done ∨ k ∈ leaf.keyed)
    (hkeyed : ∀ k, k ∉ path.flatMap Leaf.whole →
      mid.lists k = (t.lists k).set (pick k)
        (gfold (keyGroup k pre ++ keyGroup k [leaf]) ((t.lists k).getD (pick k) [])))
    (hwhole : ∀ k ∈ rest.flatMap Leaf.whole, mid.lists k = t.lists k)
    (htags : mid.tags.length = e.dims.length) :
    Inv e t pick path (pre ++ [leaf]) rest done' mid where
  split := by rw [hI.split]; simp
  done_iff := by
    intro k
    rw [hdone k, hI.done_iff k]
    simp [List.flatMap_append]
  keyed := by intro k hk; rw [keyGroup_append]; exact hkeyed k hk
  whole := hwhole
  tags := htags

theorem getD_set_self {α : Type} (xs : List α) (p : Nat) (y d : α) (h : p < xs.length) :
    (xs.set p y).getD p d = y := by
  simp [List.getD_eq_getElem?_getD, h]

theorem set_getD_self {α : Type} (xs : List α) (p : Nat) (d : α) : xs.set p (xs.getD p d) = xs := by
  by_cases h : p < xs.length
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_set]
    split
    · subst_vars; simp [List.getD_eq_getElem?_getD, h]
    · rfl
  · exact List.set_eq_of_length_le (Nat.le_of_not_lt h)

theorem gfold_append (a b : List (Nat × List Nat × Nat)) (x : List Nat) :
    gfold (a ++ b) x = gfold b (gfold a x) := by
  simp [gfold, List.foldl_append]

theorem step_whole (e : LAggregate) (t : TState) (pick : Nat → Nat) (path : List Leaf)
    (hlin : pathLinear path) (pre rest : List Leaf) (leaf : Leaf) (done : List Nat) (c : TState)
    (hI : Inv e t pick path pre (leaf :: rest) done c) (l : Nat) (items : List (List Nat))
    (hw1 : leaf.whole = [l]) (hk1 : leaf.keyed = []) (hkg : ∀ k, keyGroup k [leaf] = [])
    (L : ListLayout) (hL : e.layout[l]? = some L) (ms : List Move)
    (hms : ∀ m ∈ ms, ∃ tag, tag < L.tags ∧ m.dim = L.base + tag)
    (hfold : ms.foldl (fun b m => b.set (m.dim - L.base) m.target) (block L (t.lists l)) =
      block L items) :
    ms.foldl (fun σ m => σ.set m.dim m.target) ((view t pick path done c).alpha e) =
        (view t pick path done (c.setList l items)).alpha e ∧
      Inv e t pick path (pre ++ [leaf]) rest done (c.setList l items) := by
  have hsplit := hI.split
  have hPwhole : path.flatMap Leaf.whole =
      pre.flatMap Leaf.whole ++ ([l] ++ rest.flatMap Leaf.whole) := by
    rw [hsplit]; simp [List.flatMap_append, hw1]
  have hlP : l ∈ path.flatMap Leaf.whole := by rw [hPwhole]; simp
  have hnd : l ∉ done := by
    intro hd
    have h1 := (hI.done_iff l).1 hd
    have h2 : l ∈ path.flatMap Leaf.keyed := by
      rw [hsplit, List.flatMap_append]; exact List.mem_append_left _ h1
    exact hlin.2.2.1 l h2 hlP
  have hcl : c.lists l = t.lists l := hI.whole l (by simp [hw1])
  have hlrest : l ∉ rest.flatMap Leaf.whole := by
    have hnd := hlin.2.1
    rw [hPwhole] at hnd
    have := (List.nodup_append.1 hnd).2.1
    have this' : (l :: rest.flatMap Leaf.whole).Nodup := this
    exact (List.nodup_cons.1 this').1
  refine ⟨?_, ?_⟩
  · rw [view_setList_of_not_done t pick path done c l items hnd]
    apply alpha_fold e (view t pick path done c) hI.tags l L hL items ms hms
    have : (view t pick path done c).lists l = t.lists l := by simp [view, hnd, hcl]
    rw [this]; exact hfold
  · apply inv_next e t pick path pre rest leaf done done c _ hI
    · intro k; simp [hk1]
    · intro k hk
      have hkl : k ≠ l := fun h => hk (h ▸ hlP)
      rw [hkg k, List.append_nil]
      simpa [TState.setList, hkl] using hI.keyed k hk
    · intro k hk
      have hkl : k ≠ l := fun h => hlrest (h ▸ hk)
      have := hI.whole k (by simp [List.flatMap_cons, hk])
      simpa [TState.setList, hkl] using this
    · exact hI.tags

theorem step_keyed (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (pick : Nat → Nat)
    (path : List Leaf) (hok : ∀ leaf ∈ path, LeafOk e leaf) (hlin : pathLinear path)
    (hfacts : ∀ leaf ∈ path, LeafFact t pick leaf) (pre rest : List Leaf) (leaf : Leaf)
    (done : List Nat) (c mid : TState) (hI : Inv e t pick path pre (leaf :: rest) done c)
    (l : Nat) (hk1 : leaf.keyed = [l])
    (hpieces : leafPieces e.layout path done leaf =
      if done.contains l then ([{}], done) else (byKey e.layout l path, l :: done))
    (hkg : ∀ k, k ≠ l → keyGroup k [leaf] = [])
    (htags : mid.tags = c.tags) (hother : ∀ k, k ≠ l → mid.lists k = c.lists k)
    (hmid : mid.lists l = (c.lists l).set (pick l)
      (gfold (keyGroup l [leaf]) ((c.lists l).getD (pick l) [])))
    (hp : pick l < (t.lists l).length) (L : ListLayout) (hL : e.layout[l]? = some L) :
    ∃ b ∈ (leafPieces e.layout path done leaf).1, En (t.alpha e) b ∧
      b.moves.foldl (fun σ m => σ.set m.dim m.target) ((view t pick path done c).alpha e) =
        (view t pick path (leafPieces e.layout path done leaf).2 mid).alpha e ∧
      Inv e t pick path (pre ++ [leaf]) rest (leafPieces e.layout path done leaf).2 mid := by
  have hsplit := hI.split
  have hlK : l ∈ path.flatMap Leaf.keyed := by
    rw [hsplit]; simp [List.flatMap_append, hk1]
  have hlW : l ∉ path.flatMap Leaf.whole := hlin.2.2.1 l hlK
  have hpos := layout_pos e hw l L hL
  have hlen := wf_tags_length e t ht
  -- the invariant after this leaf, for either value of `done`
  have hinv : ∀ done', (∀ k, k ∈ done' ↔ k ∈ done ∨ k ∈ leaf.keyed) →
      Inv e t pick path (pre ++ [leaf]) rest done' mid := by
    intro done' hdone
    apply inv_next e t pick path pre rest leaf done done' c mid hI hdone
    · intro k hk
      by_cases hkl : k = l
      · subst hkl
        rw [hmid, hI.keyed k hk, getD_set_self _ _ _ _ hp, List.set_set, gfold_append]
      · rw [hkg k hkl, List.append_nil, hother k hkl]; exact hI.keyed k hk
    · intro k hk
      have hkP : k ∈ path.flatMap Leaf.whole := by
        rw [hsplit]; simp only [List.flatMap_append, List.flatMap_cons, List.mem_append]
        exact Or.inr (Or.inr hk)
      have hkl : k ≠ l := fun h => hlW (h ▸ hkP)
      rw [hother k hkl]
      exact hI.whole k (by simp [List.flatMap_cons, hk])
    · rw [htags]; exact hI.tags
  by_cases hd : l ∈ done
  · have hc : done.contains l = true := by simpa using hd
    rw [hpieces, if_pos hc]
    refine ⟨{}, by simp, ⟨(by intro m h; cases h), (by intro g h; cases h)⟩, ?_, ?_⟩
    · have : view t pick path done mid = view t pick path done c := by
        simp only [view, htags]
        congr 1
        funext k
        by_cases hk : k ∈ done
        · simp [hk]
        · have hkl : k ≠ l := fun h => hk (h ▸ hd)
          simp [hk, hother k hkl]
      rw [this]; rfl
    · exact hinv done (by intro k; simp [hk1]; intro h; exact h ▸ hd)
  · have hc : ¬ (done.contains l = true) := by simpa using hd
    rw [hpieces, if_neg hc]
    have hpre : keyGroup l pre = [] :=
      keyGroup_nil l pre (fun h => hd ((hI.done_iff l).2 h))
    have hcl : c.lists l = t.lists l := by
      rw [hI.keyed l hlW, hpre]; exact set_getD_self _ _ _
    have hx0 : (t.lists l).getD (pick l) [] = (t.lists l)[pick l] := by
      simp [List.getD_eq_getElem?_getD, hp]
    have hxw : Within L.sizes (t.lists l)[pick l] :=
      wf_line e t ht l L hL _ (List.getElem_mem hp)
    have hgroup := keyGroup_ok e l L hL path hok
    obtain ⟨hyw, hytag⟩ := gfold_tag L hpos (keyGroup l path) _ hxw
      (fun g hg => ⟨(hgroup g hg).1, (hgroup g hg).2.1⟩)
    have hs := tagOf_lt L _ hxw
    have hall : (keyGroup l path).all
        (fun g => g.2.1.contains (L.digit (L.tagOf (t.lists l)[pick l]) g.1)) = true := by
      rw [List.all_eq_true]
      intro g hg
      rw [digit_tagOf L _ hxw g.1 (hgroup g hg).1 hpos, ← hx0]
      exact keyGroup_facts t pick l path hfacts g hg
    have hmem := byKey_mem e.layout l L path hL _ hs hall
    have hview : view t pick path (l :: done) mid =
        (view t pick path done c).setList l
          ((t.lists l).set (pick l) (gfold (keyGroup l path) (t.lists l)[pick l])) := by
      rw [view_cons t pick path done c mid l htags hother, keyedFinal, hx0]
    have hvl : (view t pick path done c).lists l = t.lists l := by simp [view, hd, hcl]
    have hinv' := hinv (l :: done) (by intro k; simp [hk1, or_comm])
    by_cases hu : (keyGroup l path).foldl (fun t g => L.withDigit t g.1 g.2.2)
        (L.tagOf (t.lists l)[pick l]) = L.tagOf (t.lists l)[pick l]
    · refine ⟨_, hmem.1 hu, ⟨(by intro m h; cases h), ?_⟩, ?_, hinv'⟩
      · intro g hg
        simp only [List.mem_singleton] at hg; subst hg
        simp only [TagExpr.eval]
        rw [alpha_count e t hlen l L hL _ hs]
        have h1 := cnt_pos L (t.lists l) (pick l) hp
        simp only [cnt] at h1
        have : min 2 ((t.lists l).countP fun states =>
              L.tagOf states == L.tagOf (t.lists l)[pick l]) = 1 ∨
            min 2 ((t.lists l).countP fun states =>
              L.tagOf states == L.tagOf (t.lists l)[pick l]) = 2 := by omega
        rcases this with h | h <;> simp [h]
      · rw [hview]
        apply alpha_fold e (view t pick path done c) hI.tags l L hL _ [] (by intro m h; cases h)
        rw [hvl]
        exact (block_set_eq L (t.lists l) (pick l) hp _ (by rw [hytag]; exact hu)).symm
    · have hne : L.tagOf (gfold (keyGroup l path) (t.lists l)[pick l]) ≠
          L.tagOf (t.lists l)[pick l] := by rw [hytag]; exact hu
      obtain ⟨m1, hm1, m2, hm2, hd1, hd2, hs1, hs2, hblock⟩ :=
        block_set_ne L (t.lists l) (pick l) hp _ hne hs (tagOf_lt L _ hyw)
      have hm2' : m2 ∈ arrive (L.base + (keyGroup l path).foldl
          (fun t g => L.withDigit t g.1 g.2.2) (L.tagOf (t.lists l)[pick l])) := by
        rw [← hytag]; exact hm2
      refine ⟨_, hmem.2 hu m1 hm1 m2 hm2', ⟨?_, (by intro g h; cases h)⟩, ?_, hinv'⟩
      · intro m hm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl
        · rw [hd1, alpha_count e t hlen l L hL _ hs]; exact hs1
        · rw [hd2, alpha_count e t hlen l L hL _ (tagOf_lt L _ hyw)]; exact hs2
      · rw [hview]
        apply alpha_fold e (view t pick path done c) hI.tags l L hL _ [m1, m2]
        · intro m hm
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with rfl | rfl
          · exact ⟨_, hs, hd1⟩
          · exact ⟨_, tagOf_lt L _ hyw, hd2⟩
        · rw [hvl]
          simp only [List.foldl_cons, List.foldl_nil, hd1, hd2, Nat.add_sub_cancel_left]
          exact hblock

theorem foldl_and_eval' (σ : AbsState) : ∀ (gs : List TagExpr) (init : TagExpr),
    (gs.foldl (fun acc g => TagExpr.and acc g) init).eval σ =
      (init.eval σ && gs.all fun g => g.eval σ)
  | [], init => by simp
  | g :: gs, init => by
    simp only [List.foldl_cons, List.all_cons]
    rw [foldl_and_eval' σ gs]; simp [TagExpr.eval, Bool.and_assoc]

/-- One leaf: the lowering has an alternative that matches what the leaf
does, and the invariant goes on. -/
theorem step_leaf (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (pick : Nat → Nat)
    (path : List Leaf) (hok : ∀ leaf ∈ path, LeafOk e leaf) (hlin : pathLinear path)
    (hfacts : ∀ leaf ∈ path, LeafFact t pick leaf) (pre rest : List Leaf) (leaf : Leaf)
    (done : List Nat) (c mid : TState) (hI : Inv e t pick path pre (leaf :: rest) done c)
    (hs : LStep (t.alpha e) t pick e.startLines leaf c mid) :
    ∃ b ∈ (leafPieces e.layout path done leaf).1, En (t.alpha e) b ∧
      b.moves.foldl (fun σ m => σ.set m.dim m.target) ((view t pick path done c).alpha e) =
        (view t pick path (leafPieces e.layout path done leaf).2 mid).alpha e ∧
      Inv e t pick path (pre ++ [leaf]) rest (leafPieces e.layout path done leaf).2 mid := by
  have hleafP : leaf ∈ path := by rw [hI.split]; simp
  have hokl := hok leaf hleafP
  have hlen := wf_tags_length e t ht
  cases hs with
  | require g _ hg =>
    refine ⟨{ guards := [g] }, by simp [leafPieces], ⟨(by intro m h; cases h), ?_⟩, rfl, ?_⟩
    · intro g' h; simp only [List.mem_singleton] at h; subst h; exact hg
    · apply inv_next e t pick path pre rest _ done done c c hI
      · intro k; simp [Leaf.keyed]
      · intro k hk; simpa [keyGroup] using hI.keyed k hk
      · intro k hk; exact hI.whole k (by simp [List.flatMap_cons, hk])
      · exact hI.tags
  | move m _ hsrc =>
    obtain ⟨hd, -⟩ := hokl
    refine ⟨{ moves := [m] }, by simp [leafPieces], ⟨?_, (by intro g h; cases h)⟩, ?_, ?_⟩
    · intro m' h; simp only [List.mem_singleton] at h; subst h
      rw [alpha_tag e t _ (by omega)]; exact hsrc
    · have hv : view t pick path done (c.setTag m.dim m.target) =
          (view t pick path done c).setTag m.dim m.target := rfl
      show ([m].foldl _ _ : AbsState) = (view t pick path done (c.setTag m.dim m.target)).alpha e
      rw [hv, alpha_setTag e _ _ _ (by show m.dim < c.tags.length; rw [hI.tags]; exact hd)]
      rfl
    · apply inv_next e t pick path pre rest _ done done c _ hI
      · intro k; simp [Leaf.keyed]
      · intro k hk; simpa [keyGroup, TState.setTag] using hI.keyed k hk
      · intro k hk; exact hI.whole k (by simp [List.flatMap_cons, hk])
      · simp [TState.setTag, hI.tags]
  | line l d ss tg _ h1 h2 =>
    obtain ⟨sizes, hsz, -⟩ := hokl
    obtain ⟨L, hL, -⟩ := layout_of_lists e l sizes hsz
    exact step_keyed e hw t ht pick path hok hlin hfacts pre rest _ done c _ hI l rfl rfl
      (by intro k hk; have : ¬ (l = k) := fun h => hk h.symm; simp [keyGroup, this])
      rfl (by intro k hk; simp [TState.setList, hk])
      (by simp [TState.setList, keyGroup, gfold]) h1 L hL
  | touch l _ h1 =>
    have hsz : e.lists[l]? = some e.lists[l] := List.getElem?_eq_getElem hokl
    obtain ⟨L, hL, -⟩ := layout_of_lists e l _ hsz
    exact step_keyed e hw t ht pick path hok hlin hfacts pre rest _ done c c hI l rfl rfl
      (by intro k _; simp [keyGroup]) rfl (fun _ _ => rfl)
      (by simp only [keyGroup, List.filterMap_cons, List.filterMap_nil, gfold, List.foldl_nil]
          exact (set_getD_self _ _ _).symm) h1 L hL
  | append l x _ hx =>
    have hsz : e.lists[l]? = some e.lists[l] := List.getElem?_eq_getElem hokl
    obtain ⟨L, hL, -⟩ := layout_of_lists e l _ hsz
    have hst := start_tag e l L hL x hx
    have hposL := starts_lt e hw l L hL _ hst
    obtain ⟨m, hm, hd, hsrc, hblock⟩ := block_append L (t.lists l) x _ rfl hposL
    have hlp : leafPieces e.layout path done (.append l) =
        ((L.starts.flatMap fun s => arrive (L.base + s)).map fun m => ({ moves := [m] } : Piece),
          done) := by
      simp only [leafPieces, hL]
    rw [hlp]
    obtain ⟨hfold, hinv⟩ := step_whole e t pick path hlin pre rest _ done c hI l
      (t.lists l ++ [x]) rfl rfl
      (by intro k; simp [keyGroup]) L hL [m]
      (by intro m' h; simp only [List.mem_singleton] at h; subst h
          exact ⟨L.tagOf x, hposL, by simpa using hd⟩)
      (by simp only [List.foldl_cons, List.foldl_nil, hd, Nat.add_sub_cancel_left]; exact hblock)
    refine ⟨{ moves := [m] }, List.mem_map.2 ⟨m, List.mem_flatMap.2 ⟨_, hst, hm⟩, rfl⟩,
      ⟨?_, (by intro g h; cases h)⟩, hfold, hinv⟩
    intro m' h; simp only [List.mem_singleton] at h; subst h
    have := alpha_count e t hlen l L hL (L.tagOf x) hposL
    rw [hd, this]; exact hsrc
  | remove l i _ h1 =>
    have hsz : e.lists[l]? = some e.lists[l] := List.getElem?_eq_getElem hokl
    obtain ⟨L, hL, -⟩ := layout_of_lists e l _ hsz
    have hxw := wf_line e t ht l L hL _ (List.getElem_mem h1)
    have hs := tagOf_lt L _ hxw
    obtain ⟨m, hm, hd, hsrc, hblock⟩ := block_remove L (t.lists l) i h1 hs
    have hlp : leafPieces e.layout path done (.remove l) =
        ((List.range L.tags).flatMap fun tag =>
          (leave (L.base + tag)).map fun m => ({ moves := [m] } : Piece), done) := by
      simp only [leafPieces, hL]
    rw [hlp]
    obtain ⟨hfold, hinv⟩ := step_whole e t pick path hlin pre rest _ done c hI l
      ((t.lists l).eraseIdx i) rfl rfl (by intro k; simp [keyGroup]) L hL [m]
      (by intro m' h; simp only [List.mem_singleton] at h; subst h; exact ⟨_, hs, hd⟩)
      (by simp only [List.foldl_cons, List.foldl_nil, hd, Nat.add_sub_cancel_left]; exact hblock)
    refine ⟨{ moves := [m] },
      List.mem_flatMap.2 ⟨_, List.mem_range.2 hs, List.mem_map.2 ⟨m, hm, rfl⟩⟩,
      ⟨?_, (by intro g h; cases h)⟩, hfold, hinv⟩
    intro m' h; simp only [List.mem_singleton] at h; subst h
    rw [hd, alpha_count e t hlen l L hL _ hs]; exact hsrc
  | each l body O items _ h1 =>
    obtain ⟨sizes, hsz, hbody⟩ := hokl
    obtain ⟨L, hL, rfl⟩ := layout_of_lists e l sizes hsz
    obtain ⟨p, hp, hg, hsrc, hms, hblock⟩ := each_block e hw t ht l L hL body hbody O items h1
    obtain ⟨hfold, hinv⟩ := step_whole e t pick path hlin pre rest _ done c hI l items rfl rfl
      (by intro k; simp [keyGroup]) L hL p.moves hms hblock
    exact ⟨p, hp, ⟨hsrc, hg⟩, hfold, hinv⟩

theorem sim (e : LAggregate) (hw : e.Wf) (t : TState) (ht : t.Wf e) (pick : Nat → Nat)
    (path : List Leaf) (hok : ∀ leaf ∈ path, LeafOk e leaf) (hlin : pathLinear path)
    (hfacts : ∀ leaf ∈ path, LeafFact t pick leaf) :
    ∀ (rest pre : List Leaf) (done : List Nat) (c c' : TState),
      Inv e t pick path pre rest done c →
      LRun (t.alpha e) t pick e.startLines rest c c' →
      ∃ bs, Choice e.layout path rest done bs ∧ (∀ b ∈ bs, En (t.alpha e) b) ∧
        (bs.flatMap (·.moves)).foldl (fun σ m => σ.set m.dim m.target)
          ((view t pick path done c).alpha e) = c'.alpha e
  | [], pre, done, c, c', hI, hrun => by
    cases hrun
    refine ⟨[], rfl, (by intro b h; cases h), ?_⟩
    have hpath : path = pre := by simpa using hI.split
    have : view t pick path done c = c := by
      cases c with
      | mk tags lists =>
        simp only [view]
        congr 1
        funext l
        by_cases hl : l ∈ done
        · have h1 : l ∈ path.flatMap Leaf.keyed := by rw [hpath]; exact (hI.done_iff l).1 hl
          have h2 := hI.keyed l (hlin.2.2.1 l h1)
          simp only [hl, if_true, keyedFinal]
          rw [hpath]; exact h2.symm
        · simp [hl]
    rw [this]; rfl
  | leaf :: rest, pre, done, c, c', hI, hrun => by
    cases hrun with
    | cons _ _ _ mid _ hs hr =>
      obtain ⟨b, hb, hen, hfold, hinv⟩ :=
        step_leaf e hw t ht pick path hok hlin hfacts pre rest leaf done c mid hI hs
      obtain ⟨bs, hch, hens, hfolds⟩ :=
        sim e hw t ht pick path hok hlin hfacts rest (pre ++ [leaf]) _ mid c' hinv hr
      refine ⟨b :: bs, ⟨b, bs, rfl, hb, hch⟩, ?_, ?_⟩
      · intro b' hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hen
        · exact hens b' hb'
      · rw [List.flatMap_cons, List.foldl_append, hfold]; exact hfolds

/-- `lower_steps` (PLAN.md E5): a successful run of a public change action
on real lists is one step of the lowered aggregate on capped counts (§11.2). -/
theorem lower_steps (e : LAggregate) (hw : e.Wf) (a : LAction) (ha : a ∈ e.actions)
    (hpub : a.priv = false) (hchange : a.delete = false) (hlin : a.Linear e)
    (t t' : TState) (ht : t.Wf e)
    (hstep : TStep e.startLines a t t') :
    Step e.lower (t.alpha e) (t'.alpha e) := by
  obtain ⟨hguard, pick, hbody⟩ := hstep
  have hact := hw.2.2.1 a ha
  obtain ⟨p, hp, hrun⟩ := tbody_paths e hw t ht pick _ a.body hact.2 t t' hbody
  have hrunP : LRun (t.alpha e) t pick e.startLines
      (Leaf.require (lowerExpr e.layout a.guard) :: p) t t' :=
    .cons _ _ _ _ _ (.require _ t (by rw [lower_expr e hw a.guard hact.1 t ht]; exact hguard)) hrun
  have hokP : ∀ leaf ∈ Leaf.require (lowerExpr e.layout a.guard) :: p, LeafOk e leaf := by
    intro leaf hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact lowerExpr_wf e none a.guard hact.1
    · exact bodyPaths_ok e a.body hact.2 p hp leaf hl
  have hlinP : pathLinear (Leaf.require (lowerExpr e.layout a.guard) :: p) := by
    simpa [pathLinear, Leaf.whole, Leaf.keyed] using hlin.2 p hp
  have hfacts := lrun_facts hrunP
  have hInv : Inv e t pick (Leaf.require (lowerExpr e.layout a.guard) :: p) []
      (Leaf.require (lowerExpr e.layout a.guard) :: p) [] t :=
    { split := rfl
      done_iff := by intro l; simp
      keyed := by intro l _; simp only [keyGroup, List.filterMap_nil, gfold, List.foldl_nil]
                  exact (set_getD_self _ _ _).symm
      whole := fun _ _ => rfl
      tags := wf_tags_length e t ht }
  obtain ⟨bs, hch, hen, hfold⟩ := sim e hw t ht pick _ hokP hlinP hfacts _ [] [] t t' hInv hrunP
  have hview : view t pick (Leaf.require (lowerExpr e.layout a.guard) :: p) [] t = t := by
    cases t; simp [view]
  rw [hview] at hfold
  have hpiece := choice_mem e.layout _ _ [] [{}] {} bs (by simp) hch
  let b : Action :=
    { name := a.name,
      moves := (bs.foldl Piece.join {}).moves,
      guard := (bs.foldl Piece.join {}).guards.foldl (fun acc g => .and acc g) (.lit true) }
  have hmem : b ∈ e.lower.changes := by
    simp only [AggregateDecl.changes, List.mem_filter]
    refine ⟨?_, by simp [b]⟩
    simp only [LAggregate.lower, List.mem_flatMap]
    refine ⟨a, ha, ?_⟩
    unfold LAggregate.steps
    simp only [hpub, hchange, Bool.false_eq_true, if_false, List.mem_flatMap, List.mem_map]
    refine ⟨p, ?_, _, hpiece, rfl⟩
    rw [topPaths_noCalls _ _ _ _ hlin.1]; exact hp
  have hmoves : b.moves = bs.flatMap (·.moves) := by
    simp [b, foldl_join_moves]
  have hguards : (bs.foldl Piece.join {}).guards = bs.flatMap (·.guards) := by
    simp [foldl_join_guards]
  have hen' : b.enabled (t.alpha e) = true := by
    simp only [Action.enabled, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [hmoves] at hm
      obtain ⟨b', hb', hm'⟩ := List.mem_flatMap.1 hm
      exact (hen b' hb').1 m hm'
    · show (((bs.foldl Piece.join {}).guards.foldl (fun acc g => TagExpr.and acc g)
        (.lit true)).eval (t.alpha e)) = true
      rw [foldl_and_eval', hguards]
      simp only [TagExpr.eval, Bool.true_and, List.all_eq_true]
      intro g hg
      obtain ⟨b', hb', hg'⟩ := List.mem_flatMap.1 hg
      exact (hen b' hb').2 g hg'
  have hfire : b.fire (t.alpha e) = t'.alpha e := by
    simp only [Action.fire]; rw [hmoves]; exact hfold
  have := Step.fire b (t.alpha e) hmem hen'
  rwa [hfire] at this

end Entia.Core
