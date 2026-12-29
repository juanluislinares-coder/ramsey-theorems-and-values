import K2Upper
import Mathlib.Tactic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Finset BigOperators

/-! # Four wheels and four fixed points: exact values of `R(K_{2,k+1}, K_{2,k+1})`
The construction (four blocks over an abelian group of order `k-1` and four fixed points) and the two
witnesses for `237` and `309` come from a computer search. Here it is proved for every finite abelian group. -/
namespace K2nRamsey

/-- A symmetric sign matrix with zero row sums whose rows have nonpositive products is a coloring
of `4k` points without a one-colored `K_{2,k+1}`. -/
theorem lower_of_matrix {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (hc : Fintype.card V = 4 * k)
    (M : V → V → ℤ) (h1 : ∀ x y, M x y = 1 ∨ M x y = -1) (hs : ∀ x y, M x y = M y x)
    (h0 : ∀ x, ∑ y, M x y = 0) (hn : ∀ x y, x ≠ y → ∑ z, M x z * M y z ≤ 0) :
    ¬ Forces (k + 1) (k + 1) V := by
  intro h
  obtain ⟨x, y, hxy, hb⟩ := h (fun x y => decide (M x y = 1)) (fun x y => by simp only [hs x y])
  have H (e : ℤ) (he : e = 1 ∨ e = -1) :
      ((univ.filter fun z => M x z = e ∧ M y z = e).card : ℤ) ≤ k := by
    have t : 4 * ((univ.filter fun z => M x z = e ∧ M y z = e).card : ℤ) =
        ∑ z, (1 + e * M x z) * (1 + e * M y z) := by
      rw [card_filter]; push_cast; rw [mul_sum]; refine sum_congr rfl fun z _ => ?_
      rcases he with rfl | rfl <;> rcases h1 x z with a | a <;> rcases h1 y z with b | b <;> norm_num [a, b]
    have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have w : ∀ z, (1 + e * M x z) * (1 + e * M y z) = 1 + e * M x z + e * M y z + M x z * M y z :=
      fun z => by linear_combination (M x z * M y z) * ee
    have u : ∑ z, (1 + e * M x z) * (1 + e * M y z) = 4 * k + ∑ z, M x z * M y z := by
      simp only [w, sum_add_distrib, ← mul_sum, h0]; simp [hc]
    linarith [hn x y hxy]
  rcases hb with hb | hb
  · have le : redCommon (fun x y => decide (M x y = 1)) x y ≤
        (univ.filter fun z => M x z = 1 ∧ M y z = 1).card := by
      refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hz ⊢
      exact hz.2.2
    have := H 1 (Or.inl rfl); omega
  · have le : blueCommon (fun x y => decide (M x y = 1)) x y ≤
        (univ.filter fun z => M x z = -1 ∧ M y z = -1).card := by
      refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not] at hz ⊢
      exact ⟨(h1 x z).resolve_left hz.2.2.1, (h1 y z).resolve_left hz.2.2.2⟩
    have := H (-1) (Or.inr rfl); omega

/-- **Integral square roots are colorings.** If `F` is an integral symmetric matrix with row sums `2k`
and `F² = L + kJ`, with `L = kI - u` and `u ≥ 0` off the diagonal, then `F` has entries `0, 1` only
and it is a coloring of `4k` points without a one-colored `K_{2,k+1}`. -/
theorem integral_root {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (hc : Fintype.card V = 4 * k)
    (F u : V → V → ℤ) (hs : ∀ x y, F x y = F y x) (h0 : ∀ x, ∑ y, F x y = 2 * k) (hu : ∀ x y, 0 ≤ u x y)
    (h2 : ∀ x y, ∑ z, F x z * F y z = (if x = y then (k : ℤ) else - u x y) + k) :
    (∀ x y, F x y = 0 ∨ F x y = 1) ∧ ¬ Forces (k + 1) (k + 1) V := by
  have pos (t : ℤ) : 0 ≤ t * t - t := by
    rcases le_or_gt t 0 with a | a <;> nlinarith
  have one (x y) : F x y = 0 ∨ F x y = 1 := by
    have z : ∑ y, (F x y * F x y - F x y) = 0 := by
      rw [sum_sub_distrib, h2, h0]; simp; ring
    have := (sum_eq_zero_iff_of_nonneg fun y _ => pos (F x y)).1 z y (mem_univ y)
    have e : F x y * (F x y - 1) = 0 := by linarith
    rcases mul_eq_zero.1 e with a | a
    · exact Or.inl a
    · exact Or.inr (by linarith)
  refine ⟨one, lower_of_matrix k hc (fun x y => 2 * F x y - 1) (fun x y => ?_) (fun x y => by simp only [hs x y])
    (fun x => ?_) (fun x y hxy => ?_)⟩
  · rcases one x y with a | a <;> simp [a]
  · simp only [sum_sub_distrib, ← mul_sum, h0]; simp [hc]; ring
  · have w : ∀ z, (2 * F x z - 1) * (2 * F y z - 1) = 4 * (F x z * F y z) - 2 * F x z - 2 * F y z + 1 :=
      fun z => by ring
    simp only [w, sum_add_distrib, sum_sub_distrib, ← mul_sum, h0, h2, if_neg hxy]
    simp [hc]; linarith [hu x y]

section Wheel
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Correlation and convolution. -/
def corr (f g : G → ℤ) (j : G) : ℤ := ∑ t, f t * g (t + j)
def conv (f g : G → ℤ) (j : G) : ℤ := ∑ t, f t * g (j - t)

theorem sum_pm (f g : G → ℤ) (p q : G) : ∑ x, f (x + p) * g (q - x) = conv f g (p + q) :=
  Fintype.sum_equiv (Equiv.addRight p) _ _ fun x => by
    simp only [Equiv.coe_addRight]; congr 2; abel
theorem sum_mp (f g : G → ℤ) (p q : G) : ∑ x, f (p - x) * g (x + q) = conv f g (p + q) :=
  Fintype.sum_equiv (Equiv.subLeft p) _ _ fun x => by
    simp only [Equiv.subLeft_apply]; congr 2; abel
theorem sum_pp (f g : G → ℤ) (p q : G) : ∑ x, f (x + p) * g (x + q) = corr f g (q - p) :=
  Fintype.sum_equiv (Equiv.addRight p) _ _ fun x => by
    simp only [Equiv.coe_addRight]; congr 2; abel
theorem sum_mm (f g : G → ℤ) (p q : G) : ∑ x, f (p - x) * g (q - x) = corr f g (q - p) :=
  Fintype.sum_equiv (Equiv.subLeft p) _ _ fun x => by
    simp only [Equiv.subLeft_apply]; congr 2; abel
theorem conv_comm (f g : G → ℤ) (j : G) : conv f g j = conv g f j :=
  Fintype.sum_equiv (Equiv.subLeft j) _ _ fun x => by simp [mul_comm]
theorem corr_swap (f g : G → ℤ) (j : G) : corr f g j = corr g f (-j) :=
  Fintype.sum_equiv (Equiv.addRight j) _ _ fun x => by simp [mul_comm]

/-- The four constant border rows, the corner, and the 4 x 4 array of blocks. -/
def be : Fin 4 → Fin 4 → ℤ := ![![1, -1, 1, -1], ![-1, 1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, -1]]
def corner : Fin 4 → Fin 4 → ℤ := ![![1, 1, -1, -1], ![1, 1, -1, -1], ![-1, -1, 1, 1], ![-1, -1, 1, 1]]
def block (a b d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![fun i x => - a (x + -i), fun i x => b (-i - x), fun i x => b (-i - x), fun i x => d (-i - x)],
    ![fun i x => b (-i - x), fun i x => d (x + i), fun i x => a (x + -i), fun i x => - b (x + i)],
    ![fun i x => b (-i - x), fun i x => a (x + -i), fun i x => - d (x + i), fun i x => b (x + i)],
    ![fun i x => d (-i - x), fun i x => - b (x + i), fun i x => b (x + i), fun i x => a (x + -i)]]

/-- Products of rows of the blocks. -/
theorem block_rows [DecidableEq G] (a b d : G → ℤ) (q r : Fin 4) (i j : G) :
    ∑ z, ∑ x, block a b d q z i x * block a b d r z j x =
      if q = r then corr a a (i - j) + 2 * corr b b (i - j) + corr d d (i - j) else 0 := by
  have s1 (f g : G → ℤ) : corr f g (-j - -i) = corr f g (i - j) := by congr 1; abel
  have s2 (f g : G → ℤ) : corr f g (j - i) = corr g f (i - j) := by rw [corr_swap]; congr 1; abel
  have s3 (f g : G → ℤ) : corr f g (-j - i) = corr g f (j - -i) := by rw [corr_swap]; congr 1; abel
  have s4 (f g : G → ℤ) : corr f g (-j + i) = corr f g (i - j) := by congr 1; abel
  have c5 := conv_comm b d (i + -j)
  have c1 := conv_comm a b (-i + -j)
  have c2 := conv_comm b d (-i + j)
  have c3 := conv_comm a d (-i + -j)
  have c4 := conv_comm b b (-i + j)
  have r1 := corr_swap b b (i - j)
  fin_cases q <;> fin_cases r <;>
    simp [Fin.sum_univ_four, block, sum_pp, sum_mm, sum_pm, sum_mp, s1, s2, s3, s4] <;> linarith

/-- The whole matrix: four fixed points and four blocks. -/
def wheel (a b d : G → ℤ) : Fin 4 ⊕ (Fin 4 × G) → Fin 4 ⊕ (Fin 4 × G) → ℤ
  | .inl u, .inl v => corner u v
  | .inl u, .inr p => be p.1 u
  | .inr p, .inl u => be p.1 u
  | .inr p, .inr r => block a b d p.1 r.1 p.2 r.2

/-- **Four wheels.** For every finite abelian group of order `k - 1`: three sign functions of sum zero,
the first one even, with `P_a + 2 P_b + P_d ≤ -4` off zero, give a coloring of `4k` points
without a one-colored `K_{2,k+1}`. -/
theorem four_wheels [DecidableEq G] (k : ℕ) (hk : Fintype.card G + 1 = k) (h2 : 2 ≤ k) (a b d : G → ℤ)
    (a1 : ∀ x, a x = 1 ∨ a x = -1) (b1 : ∀ x, b x = 1 ∨ b x = -1) (d1 : ∀ x, d x = 1 ∨ d x = -1)
    (even : ∀ x, a (-x) = a x) (a0 : ∑ x, a x = 0) (b0 : ∑ x, b x = 0) (d0 : ∑ x, d x = 0)
    (h : ∀ j, j ≠ 0 → corr a a j + 2 * corr b b j + corr d d j ≤ -4) :
    ¬ Forces (k + 1) (k + 1) (Fin 4 ⊕ (Fin 4 × G)) := by
  have L1 : (1 : ℤ) ≤ Fintype.card G := by omega
  have ne (t : ℤ) (ht : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by rcases ht with a | a <;> simp [a]
  -- row sums of the blocks
  have rs (q z : Fin 4) (i : G) : ∑ x, block a b d q z i x = 0 := by
    have p (f : G → ℤ) (f0 : ∑ x, f x = 0) (c : G) : ∑ x, f (x + c) = 0 := by
      rw [← f0]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
    have m (f : G → ℤ) (f0 : ∑ x, f x = 0) (c : G) : ∑ x, f (c - x) = 0 := by
      rw [← f0]; exact Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ => rfl
    fin_cases q <;> fin_cases z <;> simp [block, p, m, a0, b0, d0]
  refine lower_of_matrix k (by simp [Fintype.card_sum, Fintype.card_prod]; omega) (wheel a b d) ?_ ?_ ?_ ?_
  · rintro (u | ⟨q, i⟩) (v | ⟨r, j⟩)
    · fin_cases u <;> fin_cases v <;> simp [wheel, corner]
    · fin_cases u <;> fin_cases r <;> simp [wheel, be]
    · fin_cases q <;> fin_cases v <;> simp [wheel, be]
    · fin_cases q <;> fin_cases r <;> simp only [wheel, block] <;>
        first
        | exact a1 _ | exact b1 _ | exact d1 _ | exact ne _ (a1 _) | exact ne _ (b1 _) | exact ne _ (d1 _)
  · rintro (u | ⟨q, i⟩) (v | ⟨r, j⟩)
    · fin_cases u <;> fin_cases v <;> simp [wheel, corner]
    · rfl
    · rfl
    · have e1 : a (j + -i) = a (i + -j) := by rw [← even]; congr 1; abel
      have e2 (f : G → ℤ) : f (-i - j) = f (-j - i) := by congr 1; abel
      have e3 (f : G → ℤ) : f (j + i) = f (i + j) := by congr 1; abel
      fin_cases q <;> fin_cases r <;> simp [wheel, block, e1, e2, e3]
  · rintro (u | ⟨q, i⟩)
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      fin_cases u <;> simp [wheel, corner, be, Fin.sum_univ_four]
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [wheel, rs, sum_const_zero, add_zero]
      fin_cases q <;> simp [be, Fin.sum_univ_four]
  · intro x y hxy
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases x with u | ⟨q, i⟩ <;> rcases y with v | ⟨r, j⟩
    · simp only [wheel, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl hxy | (simp [corner, be, Fin.sum_univ_four]; try linarith)
    · simp only [wheel, ← mul_sum, rs, mul_zero, sum_const_zero, add_zero]
      fin_cases u <;> fin_cases r <;> simp [corner, be, Fin.sum_univ_four]
    · simp only [wheel, ← sum_mul, rs, zero_mul, sum_const_zero, add_zero]
      fin_cases q <;> fin_cases v <;> simp [corner, be, Fin.sum_univ_four]
    · simp only [wheel, block_rows]
      by_cases e : q = r
      · subst r
        have ij : i - j ≠ 0 := fun t => hxy (by rw [sub_eq_zero.1 t])
        have b4 : ∑ u, be q u * be q u = 4 := by fin_cases q <;> simp [be, Fin.sum_univ_four]
        rw [if_pos rfl, b4]; linarith [h _ ij]
      · rw [if_neg e, add_zero]
        fin_cases q <;> fin_cases r <;> first | exact absurd rfl e | simp [be, Fin.sum_univ_four]

/-- With the upper bound `upper`, the exact value. -/
theorem exact_wheels [DecidableEq G] (k p q : ℕ) (hk : Fintype.card G + 1 = k) (h3 : 3 ≤ k) (pp : p.Prime)
    (p3 : p % 4 = 3) (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q) (a b d : G → ℤ)
    (a1 : ∀ x, a x = 1 ∨ a x = -1) (b1 : ∀ x, b x = 1 ∨ b x = -1) (d1 : ∀ x, d x = 1 ∨ d x = -1)
    (even : ∀ x, a (-x) = a x) (a0 : ∑ x, a x = 0) (b0 : ∑ x, b x = 0) (d0 : ∑ x, d x = 0)
    (h : ∀ j, j ≠ 0 → corr a a j + 2 * corr b b j + corr d d j ≤ -4) :
    Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  refine ⟨upper k p q h3 pp p3 hp hq (Fintype.card_fin _), fun M hM => ?_⟩
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (Fin 4 ⊕ (Fin 4 × G)) := by
    simp [Fintype.card_sum, Fintype.card_prod]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact four_wheels k hk (by omega) a b d a1 b1 d1 even a0 b0 d0 h (Forces.mono f hM)
end Wheel
end K2nRamsey
