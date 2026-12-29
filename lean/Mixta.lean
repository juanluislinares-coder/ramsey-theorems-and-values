import Par76
set_option maxHeartbeats 3000000
open Finset BigOperators

/-! # One principle for both recipes, and the recipe for `n ≡ 2 (mod 4)`
`two_blocks` is the common principle. `mixed_lower` is the construction found by the AI assistant GPT: a symmetric conference core
and a sign matrix `F` with `F Fᵀ = Fᵀ F = (k-1) I + J` (a symmetric design). -/
namespace K2nRamsey
open Matrix

/-- **The principle.** Two symmetric matrices with `U ± V` of signs, rows of `U` adding to 0, and
`U² ≤ -|V²|` off the diagonal, `U² ≤ V²` on it, give a coloring of `4k` points without a one-colored `K_{2,k+1}`. -/
theorem two_blocks {W : Type} [Fintype W] [DecidableEq W] (k : ℕ) (hk : Fintype.card W = 2 * k) (U V : W → W → ℤ)
    (us : ∀ x y, U x y = U y x) (vs : ∀ x y, V x y = V y x)
    (p : ∀ x y, U x y + V x y = 1 ∨ U x y + V x y = -1) (m : ∀ x y, U x y - V x y = 1 ∨ U x y - V x y = -1)
    (u0 : ∀ x, ∑ y, U x y = 0) (le : ∀ x y, x ≠ y → ∑ z, U x z * U y z + ∑ z, V x z * V y z ≤ 0)
    (ge : ∀ x y, ∑ z, U x z * U y z ≤ ∑ z, V x z * V y z) : ¬ Forces (k + 1) (k + 1) (W ⊕ W) := by
  have a (x y) : ∑ z, (U x z + V x z) * (U y z + V y z) + ∑ z, (U x z - V x z) * (U y z - V y z) =
      2 * (∑ z, U x z * U y z + ∑ z, V x z * V y z) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun z _ => by ring
  have b (x y) : ∑ z, (U x z + V x z) * (U y z - V y z) + ∑ z, (U x z - V x z) * (U y z + V y z) =
      2 * (∑ z, U x z * U y z - ∑ z, V x z * V y z) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun z _ => by ring
  have b' (x y) : ∑ z, (U x z - V x z) * (U y z + V y z) + ∑ z, (U x z + V x z) * (U y z - V y z) =
      2 * (∑ z, U x z * U y z - ∑ z, V x z * V y z) := by rw [add_comm, b]
  have a' (x y) : ∑ z, (U x z - V x z) * (U y z - V y z) + ∑ z, (U x z + V x z) * (U y z + V y z) =
      2 * (∑ z, U x z * U y z + ∑ z, V x z * V y z) := by rw [add_comm, a]
  refine lower_of_matrix k (by simp [hk]; ring)
    (fun x y => match x, y with
      | .inl x, .inl y => U x y + V x y
      | .inl x, .inr y => U x y - V x y
      | .inr x, .inl y => U x y - V x y
      | .inr x, .inr y => U x y + V x y) ?_ ?_ ?_ ?_
  · rintro (x | x) (y | y) <;> first | exact p x y | exact m x y
  · rintro (x | x) (y | y) <;> simp only [us x y, vs x y]
  · rintro (x | x) <;> simp only [Fintype.sum_sum_type, sum_add_distrib, sum_sub_distrib, u0] <;> ring
  · rintro (x | x) (y | y) h <;> simp only [Fintype.sum_sum_type]
    · rw [a]; have := le x y (fun e => h (by rw [e])); linarith
    · rw [b]; have := ge x y; linarith
    · rw [b']; have := ge x y; linarith
    · rw [a']; have := le x y (fun e => h (by rw [e])); linarith

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **The recipe for `n ≡ 2 (mod 4)`.** -/
theorem mixed_lower (k : ℕ) (hk : Fintype.card K = k) (Q F : K → K → ℤ)
    (qs : ∀ x y, Q x y = Q y x) (qd : ∀ x, Q x x = 0) (q1 : ∀ x y, x ≠ y → Q x y = 1 ∨ Q x y = -1) (q0 : ∀ x, ∑ y, Q x y = 0)
    (qq : ∀ x y, ∑ z, Q x z * Q y z = (if x = y then (k : ℤ) else 0) - 1)
    (f1 : ∀ x y, F x y = 1 ∨ F x y = -1)
    (ff : ∀ x y, ∑ z, F x z * F y z = (if x = y then (k : ℤ) - 1 else 0) + 1)
    (ft : ∀ x y, ∑ z, F z x * F z y = (if x = y then (k : ℤ) - 1 else 0) + 1) :
    ¬ Forces (k + 1) (k + 1) ((K ⊕ K) ⊕ (K ⊕ K)) := by
  have ne (t : ℤ) (h : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by rcases h with a | a <;> simp [a]
  have d (x y : K) (s : ℤ) (hs : s = 1 ∨ s = -1) : s * Q x y + (if x = y then 1 else 0) = 1 ∨ s * Q x y + (if x = y then 1 else 0) = -1 := by
    by_cases h : x = y
    · subst h; simp [qd]
    · rcases hs with e | e <;> rcases q1 x y h with a | a <;> simp [h, a, e]
  have d' (x y : K) (s : ℤ) (hs : s = 1 ∨ s = -1) : s * Q x y - (if x = y then 1 else 0) = 1 ∨ s * Q x y - (if x = y then 1 else 0) = -1 := by
    by_cases h : x = y
    · subst h; simp [qd]
    · rcases hs with e | e <;> rcases q1 x y h with a | a <;> simp [h, a, e]
  let U : K ⊕ K → K ⊕ K → ℤ := fun x y => match x, y with
    | .inl x, .inl y => Q x y
    | .inr x, .inr y => - Q x y
    | _, _ => 0
  let V : K ⊕ K → K ⊕ K → ℤ := fun x y => match x, y with
    | .inl x, .inl y => if x = y then 1 else 0
    | .inr x, .inr y => - if x = y then 1 else 0
    | .inl x, .inr y => F x y
    | .inr x, .inl y => F y x
  have uu : ∀ x y, ∑ z, U x z * U y z = (if x = y then (k : ℤ) else 0) - (match x, y with | .inl _, .inl _ => 1 | .inr _, .inr _ => 1 | _, _ => 0) := by
    rintro (x | x) (y | y) <;> simp [U, Fintype.sum_sum_type, qq]
  have vv : ∀ x y, ∑ z, V x z * V y z = (if x = y then (k : ℤ) else 0) + (match x, y with | .inl _, .inl _ => 1 | .inr _, .inr _ => 1 | _, _ => 0) := by
    rintro (x | x) (y | y)
    · simp only [V, Fintype.sum_sum_type, ff, Sum.inl.injEq]
      by_cases h : x = y
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · simp [V, Fintype.sum_sum_type]
    · simp [V, Fintype.sum_sum_type]
    · simp only [V, Fintype.sum_sum_type, ft, Sum.inr.injEq]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
  refine two_blocks k (by simp [hk]; ring) U V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) (y | y) <;> simp [U, qs x y]
  · rintro (x | x) (y | y) <;> simp [V, eq_comm (a := x)]
  · rintro (x | x) (y | y) <;> simp only [U, V, zero_add]
    · simpa using d x y 1 (Or.inl rfl)
    · exact f1 _ _
    · exact f1 _ _
    · simpa [sub_eq_add_neg] using d' x y (-1) (Or.inr rfl)
  · rintro (x | x) (y | y) <;> simp only [U, V, zero_sub]
    · simpa using d' x y 1 (Or.inl rfl)
    · exact ne _ (f1 _ _)
    · exact ne _ (f1 _ _)
    · simpa using d x y (-1) (Or.inr rfl)
  · rintro (x | x) <;> simp [U, Fintype.sum_sum_type, q0]
  · intro x y h
    rw [uu, vv, if_neg h]; linarith
  · intro x y
    rw [uu, vv]; rcases x with x | x <;> rcases y with y | y <;> simp only [] <;> linarith

/-- With the Paley core: a finite field of `q ≡ 1 (mod 4)` elements and a sign matrix of the design. -/
theorem design_lower {L : Type} [Field L] [Fintype L] [DecidableEq L] (h : Fintype.card L % 4 = 1) (F : L → L → ℤ)
    (f1 : ∀ x y, F x y = 1 ∨ F x y = -1)
    (ff : ∀ x y, ∑ z, F x z * F y z = (if x = y then (Fintype.card L : ℤ) - 1 else 0) + 1)
    (ft : ∀ x y, ∑ z, F z x * F z y = (if x = y then (Fintype.card L : ℤ) - 1 else 0) + 1) :
    ¬ Forces (Fintype.card L + 1) (Fintype.card L + 1) ((L ⊕ L) ⊕ (L ⊕ L)) := by
  have h2 : ringChar L ≠ 2 := fun e => by have := FiniteField.even_card_of_char_two e; omega
  have neg (x : L) : quadraticChar L (-x) = quadraticChar L x := by
    have : quadraticChar L (-1) = 1 := by
      rw [quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero), FiniteField.isSquare_neg_one_iff]; omega
    rw [← neg_one_mul, map_mul, this, one_mul]
  refine mixed_lower (Fintype.card L) rfl (fun x y => quadraticChar L (y - x)) F ?_ ?_ ?_ ?_ ?_ f1 ff ft
  · intro x y; show quadraticChar L (y - x) = quadraticChar L (x - y); rw [← neg (x - y)]; congr 1; ring
  · intro x; simp
  · intro x y hxy; exact quadraticChar_dichotomy (sub_ne_zero.2 (Ne.symm hxy))
  · intro x
    rw [← quadraticChar_sum_zero h2]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by simp
  · intro x y; simp only [sub_eq_add_neg, chi_two h2, neg_inj]

#print axioms two_blocks
#print axioms mixed_lower
#print axioms design_lower
end K2nRamsey
