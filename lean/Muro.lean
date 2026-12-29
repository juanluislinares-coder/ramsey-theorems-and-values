import Ruedas
set_option maxHeartbeats 3000000
open Finset BigOperators
namespace K2nRamsey

/-- A sign matrix kills every vector killed by its square: each row sums to zero on every component
of the deficiency graph. -/
theorem kernel_of_square {V : Type} [Fintype V] (M : V → V → ℤ) (hs : ∀ x y, M x y = M y x) (v : V → ℤ)
    (h : ∀ x, ∑ y, (∑ z, M x z * M y z) * v y = 0) (x : V) : ∑ y, M x y * v y = 0 := by
  have e : ∑ z, (∑ y, M z y * v y) * (∑ y, M z y * v y) = 0 := by
    calc ∑ z, (∑ y, M z y * v y) * (∑ y, M z y * v y)
        = ∑ z, ∑ x, ∑ y, (M z x * v x) * (M z y * v y) := by simp_rw [sum_mul_sum]
      _ = ∑ x, v x * ∑ y, (∑ z, M x z * M y z) * v y := by
          rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ => ?_
          rw [sum_mul, mul_sum]; refine sum_congr rfl fun z _ => ?_
          rw [hs z x, hs z y]; ring
      _ = 0 := by simp [h]
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg _).1 e x (mem_univ x))

section Wall
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem sum_corr (f : G → ℤ) (c : G → ℤ) (mul : ∀ x y, c (x + y) = c x * c y) (one : ∀ x, c x * c x = 1) :
    ∑ j, c j * corr f f j = (∑ x, c x * f x) * (∑ x, c x * f x) := by
  calc ∑ j, c j * corr f f j = ∑ t, ∑ j, c j * (f t * f (t + j)) := by
        simp only [corr, mul_sum]; exact sum_comm
    _ = ∑ t, (c t * f t) * ∑ x, c x * f x := by
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun j => ?_
        simp only [Equiv.coe_addLeft, mul]
        linear_combination (-(c j * f t * f (t + j))) * one t
    _ = _ := by rw [sum_mul]

/-- Parity: a sign function of sum zero has all correlations congruent to minus the order modulo 4. -/
theorem corr_mod (f : G → ℤ) (f1 : ∀ x, f x = 1 ∨ f x = -1) (f0 : ∑ x, f x = 0) (j : G) :
    ∃ t : ℤ, corr f f j = 4 * t - Fintype.card G := by
  have p : ∑ x, f (x + j) = 0 := by
    rw [← f0]; exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun _ => rfl
  refine ⟨∑ x, (if f x = 1 ∧ f (x + j) = 1 then 1 else 0), ?_⟩
  have : ∑ x, (1 + f x) * (1 + f (x + j)) = 4 * ∑ x, (if f x = 1 ∧ f (x + j) = 1 then (1:ℤ) else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rcases f1 x with a | a <;> rcases f1 (x + j) with b | b <;> norm_num [a, b]
  rw [← this]
  have w : ∀ x, (1 + f x) * (1 + f (x + j)) = 1 + f x + f (x + j) + f x * f (x + j) := fun x => by ring
  simp only [w, sum_add_distrib, f0, p, corr]; simp

/-- On a sign character, a sign function of sum zero takes twice an odd value if the order is 2 mod 4. -/
theorem twice_odd (hG : Fintype.card G % 4 = 2) (c f : G → ℤ) (c1 : ∀ x, c x = 1 ∨ c x = -1) (c0 : ∑ x, c x = 0)
    (f1 : ∀ x, f x = 1 ∨ f x = -1) (f0 : ∑ x, f x = 0) : ∃ t : ℤ, ∑ x, c x * f x = 2 * (2 * t + 1) := by
  -- `4 * n = Σ (1+c)(1+f)` and `Σ (1+c)(1+f) = L + Σ c f`
  have : ∑ x, (1 + c x) * (1 + f x) = 4 * ∑ x, (if c x = 1 ∧ f x = 1 then (1:ℤ) else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rcases c1 x with a | a <;> rcases f1 x with b | b <;> norm_num [a, b]
  have w : ∀ x, (1 + c x) * (1 + f x) = 1 + c x + f x + c x * f x := fun x => by ring
  simp only [w, sum_add_distrib, c0, f0, sum_const, card_univ, nsmul_eq_mul, mul_one, add_zero] at this
  obtain ⟨u, hu⟩ : ∃ u : ℕ, Fintype.card G = 4 * u + 2 := ⟨Fintype.card G / 4, by omega⟩
  have hu' : (Fintype.card G : ℤ) = 4 * u + 2 := by exact_mod_cast hu
  rw [hu'] at this
  exact ⟨∑ x, (if c x = 1 ∧ f x = 1 then (1:ℤ) else 0) - u - 1, by linarith⟩

/-- **The wall of eight.** If the order of the group is 2 mod 4 and the group has a sign character `c`
(it always has one), four wheels force `k = |G| + 1` to be 3 mod 8. -/
theorem wall_of_eight (hG : Fintype.card G % 4 = 2) (c : G → ℤ) (c1 : ∀ x, c x = 1 ∨ c x = -1)
    (mul : ∀ x y, c (x + y) = c x * c y) (c0 : ∑ x, c x = 0) (a b d : G → ℤ)
    (a1 : ∀ x, a x = 1 ∨ a x = -1) (b1 : ∀ x, b x = 1 ∨ b x = -1) (d1 : ∀ x, d x = 1 ∨ d x = -1)
    (a0 : ∑ x, a x = 0) (b0 : ∑ x, b x = 0) (d0 : ∑ x, d x = 0)
    (h : ∀ j, j ≠ 0 → corr a a j + 2 * corr b b j + corr d d j ≤ -4) :
    (Fintype.card G + 1) % 8 = 3 := by
  have one (x) : c x * c x = 1 := by rcases c1 x with t | t <;> simp [t]
  have c00 : c 0 = 1 := by
    have := mul 0 0; rw [add_zero] at this
    rcases c1 0 with t | t
    · exact t
    · rw [t] at this; norm_num at this
  let T : G → ℤ := fun j => corr a a j + 2 * corr b b j + corr d d j
  have T0 : T 0 = 4 * Fintype.card G := by
    have q (f : G → ℤ) (f1 : ∀ x, f x = 1 ∨ f x = -1) : corr f f 0 = Fintype.card G := by
      have : ∀ x, f x * f (x + 0) = 1 := fun x => by rw [add_zero]; rcases f1 x with t | t <;> simp [t]
      simp [corr, this, -add_zero]
    simp only [T, q a a1, q b b1, q d d1]; ring
  have g (j : G) : ∃ t : ℤ, -4 - T j = 4 * t := by
    obtain ⟨x, hx⟩ := corr_mod a a1 a0 j
    obtain ⟨y, hy⟩ := corr_mod b b1 b0 j
    obtain ⟨z, hz⟩ := corr_mod d d1 d0 j
    exact ⟨-1 - x - 2 * y - z + Fintype.card G, by simp only [T, hx, hy, hz]; ring⟩
  choose u hu using g
  have u0 (j : G) (hj : j ≠ 0) : 0 ≤ u j := by have := h j hj; have := hu j; simp only [T] at this; linarith
  -- sums of `T` against 1 and against `c`
  have triv (f : G → ℤ) (f0 : ∑ x, f x = 0) : ∑ j, corr f f j = 0 := by
    have := sum_corr f (fun _ => 1) (by simp) (by simp)
    simpa [f0] using this
  have S1 : ∑ j, T j = 0 := by
    simp only [T, sum_add_distrib, ← mul_sum, triv a a0, triv b b0, triv d d0]; norm_num
  obtain ⟨x, hx⟩ := twice_odd hG c a c1 c0 a1 a0
  obtain ⟨y, hy⟩ := twice_odd hG c b c1 c0 b1 b0
  obtain ⟨z, hz⟩ := twice_odd hG c d c1 c0 d1 d0
  have S2 : ∑ j, c j * T j = (2 * (2 * x + 1)) ^ 2 + 2 * (2 * (2 * y + 1)) ^ 2 + (2 * (2 * z + 1)) ^ 2 := by
    have e : ∀ j, c j * T j = c j * corr a a j + 2 * (c j * corr b b j) + c j * corr d d j := fun j => by simp only [T]; ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_corr _ c mul one, hx, hy, hz]; ring
  -- split off zero
  have hT (j : G) : T j = -4 - 4 * u j := by linarith [hu j]
  have U1 : ∑ j ∈ univ.erase 0, u j = 1 := by
    have := add_sum_erase univ T (mem_univ 0)
    rw [S1, T0] at this
    have e : ∑ j ∈ univ.erase (0 : G), T j = -4 * (Fintype.card G - 1) - 4 * ∑ j ∈ univ.erase 0, u j := by
      simp only [hT, sum_sub_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ (0 : G)), card_univ]
      have : 1 ≤ Fintype.card G := Fintype.card_pos
      simp [Nat.cast_sub this]; ring
    linarith
  let W := ∑ j ∈ univ.erase 0, c j * u j
  have W1 : W ≤ 1 ∧ -1 ≤ W := by
    constructor
    · rw [← U1]; refine sum_le_sum fun j hj => ?_
      have := u0 j (ne_of_mem_erase hj); rcases c1 j with t | t <;> rw [t] <;> linarith
    · rw [← U1, ← sum_neg_distrib]; refine sum_le_sum fun j hj => ?_
      have := u0 j (ne_of_mem_erase hj); rcases c1 j with t | t <;> rw [t] <;> linarith
  have W2 : ∃ t : ℤ, W = 2 * t + 1 := by
    have : ∀ j, c j * u j = 2 * (if c j = 1 then 0 else - u j) + u j := fun j => by
      rcases c1 j with t | t <;> simp [t] ; ring
    refine ⟨∑ j ∈ univ.erase 0, (if c j = 1 then 0 else - u j), ?_⟩
    simp only [W, this, sum_add_distrib, ← mul_sum, U1]
  have U2 : ∑ j, c j * T j = 4 * Fintype.card G + 4 - 4 * W := by
    have := add_sum_erase univ (fun j => c j * T j) (mem_univ 0)
    have q := add_sum_erase univ c (mem_univ 0)
    rw [c0, c00] at q
    simp only [T0, c00] at this
    rw [← this]
    have e : ∀ j, c j * T j = -4 * c j - 4 * (c j * u j) := fun j => by rw [hT]; ring
    simp only [e, sum_sub_distrib, ← mul_sum, W]; linarith
  obtain ⟨t, ht⟩ := W2
  have sq (n : ℤ) : ∃ m : ℤ, (2 * n + 1) ^ 2 = 8 * m + 1 := by
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
    exact ⟨m, by linear_combination 4 * hm⟩
  obtain ⟨x', hx'⟩ := sq x; obtain ⟨y', hy'⟩ := sq y; obtain ⟨z', hz'⟩ := sq z
  have F : (8 * x' + 1) + 2 * (8 * y' + 1) + (8 * z' + 1) = (Fintype.card G : ℤ) + 1 - W := by
    have := S2.symm.trans U2
    have : 4 * ((2 * x + 1) ^ 2 + 2 * (2 * y + 1) ^ 2 + (2 * z + 1) ^ 2) = 4 * ((Fintype.card G : ℤ) + 1 - W) := by
      linear_combination this
    rw [hx', hy', hz'] at this; linarith
  omega
end Wall
#print axioms kernel_of_square
#print axioms wall_of_eight
end K2nRamsey
