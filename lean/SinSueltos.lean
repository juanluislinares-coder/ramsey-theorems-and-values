import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
set_option maxHeartbeats 1000000
open Finset BigOperators
/-! # The product recipe has no piece without loose points when a is odd
T, N are symmetric sign matrices of order 4a, the rows of T are orthogonal, the rows of N sum to 0,
and TN + NT is zero off the diagonal. Then a is even. -/
namespace K2nRamsey
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem no_piece_without_loose_points (a : ℕ) (hn : Fintype.card ι = 4 * a) (ha : 0 < a)
    (T N : ι → ι → ℤ) (hTs : ∀ i j, T i j = T j i) (hNs : ∀ i j, N i j = N j i)
    (hT : ∀ i j, T i j = 1 ∨ T i j = -1) (hN : ∀ i j, N i j = 1 ∨ N i j = -1)
    (hTT : ∀ i j, i ≠ j → ∑ k, T i k * T k j = 0) (hN0 : ∀ i, ∑ j, N i j = 0)
    (hc : ∀ i j, i ≠ j → ∑ k, (T i k * N k j + N i k * T k j) = 0) : Even a := by
  have hcard : ((Finset.univ : Finset ι).card : ℤ) = 4 * a := by
    rw [Finset.card_univ, hn]; push_cast; ring
  have hTd : ∀ i, ∑ k, T i k * T k i = 4 * a := by
    intro i
    have : ∀ k ∈ (Finset.univ : Finset ι), T i k * T k i = 1 := by
      intro k _; rw [hTs k i]; rcases hT i k with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  let MT : Matrix ι ι ℤ := Matrix.of T
  let MN : Matrix ι ι ℤ := Matrix.of N
  have hsq : MT * MT = (4 * (a : ℤ)) • (1 : Matrix ι ι ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simpa [MT] using hTd i
    · simpa [MT, h] using hTT i j h
  set C : Matrix ι ι ℤ := MT * MN + MN * MT with hC
  have hCapp : ∀ i j, C i j = ∑ k, (T i k * N k j + N i k * T k j) := by
    intro i j
    simp [hC, Matrix.add_apply, Matrix.mul_apply, MT, MN, Finset.sum_add_distrib]
  have hCoff : ∀ i j, i ≠ j → C i j = 0 := fun i j h => by rw [hCapp]; exact hc i j h
  have hcomm : MT * C = C * MT := by
    have h1 : MT * C = (4 * (a : ℤ)) • MN + MT * MN * MT := by
      rw [hC, Matrix.mul_add, ← Matrix.mul_assoc, hsq, ← Matrix.mul_assoc]; simp
    have h2 : C * MT = (4 * (a : ℤ)) • MN + MT * MN * MT := by
      rw [hC, Matrix.add_mul, Matrix.mul_assoc MN, hsq, Matrix.mul_smul, Matrix.mul_one, add_comm]
    rw [h1, h2]
  have hCeq : ∀ i j, C i i = C j j := by
    intro i j
    have h := congrFun (congrFun hcomm i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [hCoff k j hk, mul_zero]) (by simp)] at h
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [hCoff i k (Ne.symm hk), zero_mul]) (by simp)] at h
    have h' : T i j * C j j = C i i * T i j := h
    rcases hT i j with e | e <;> rw [e] at h' <;> linarith
  have hCsum : ∑ i, ∑ j, C i j = 0 := by
    have h1 : ∑ i, ∑ j, ∑ k, T i k * N k j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hN0, mul_zero]
    have h2 : ∑ i, ∑ j, ∑ k, N i k * T k j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have : ∑ i, N i k = 0 := by rw [← hN0 k]; exact Finset.sum_congr rfl fun i _ => hNs i k
      rw [this, zero_mul]
    simp only [hCapp, Finset.sum_add_distrib]; rw [h1, h2]; rfl
  have hCdiag : ∀ i, C i i = 0 := by
    intro i
    have h1 : ∑ x, ∑ j, C x j = ∑ _x : ι, C i i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x (fun k _ hk => hCoff x k (Ne.symm hk)) (by simp)]; exact hCeq x i
    rw [hCsum, Finset.sum_const, nsmul_eq_mul, hcard] at h1
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    rcases mul_eq_zero.mp h1.symm with h | h
    · omega
    · exact h
  have hC0 : ∀ i j, C i j = 0 := fun i j => by
    by_cases h : i = j
    · subst h; exact hCdiag i
    · exact hCoff i j h
  -- rows of T and N are orthogonal
  have hTN : ∀ i, ∑ k, T i k * N i k = 0 := by
    intro i
    have h := hCdiag i
    rw [hCapp] at h
    have : ∑ k, (T i k * N k i + N i k * T k i) = 2 * ∑ k, T i k * N i k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hNs k i, hTs k i]; ring
    omega
  -- the row sums of T are multiples of 4
  have hu : ∀ i, ∃ w : ℤ, ∑ k, T i k = 4 * w := by
    intro i
    have key : ∀ k, ∃ z : ℤ, T i k * N i k = T i k + N i k - 1 + 4 * z := by
      intro k; rcases hT i k with h | h <;> rcases hN i k with h' | h' <;> rw [h, h']
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    choose z hz using key
    have h := hTN i
    simp only [hz, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hN0,
      ← Finset.mul_sum] at h
    exact ⟨a - ∑ k, z k, by linarith⟩
  choose w hw using hu
  -- N kills the row sums of T
  have hNw : ∀ i, ∑ k, N i k * w k = 0 := by
    intro i
    have h1 : ∑ j, C i j = 0 := Finset.sum_eq_zero fun j _ => hC0 i j
    simp only [hCapp, Finset.sum_add_distrib] at h1
    have h2 : ∑ j, ∑ k, T i k * N k j = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hN0, mul_zero]
    have h3 : ∑ j, ∑ k, N i k * T k j = 4 * ∑ k, N i k * w k := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, hw]; ring
    omega
  have hsumsq : ∑ i, w i * w i = (a : ℤ) * a := by
    have h1 : ∑ i, (∑ k, T i k) * (∑ k, T i k) = 16 * ((a : ℤ) * a) := by
      have e : ∀ i, (∑ k, T i k) * (∑ k, T i k) = ∑ j, ∑ k, T j i * T i k := by
        intro i; rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hTs i j]
      simp only [e]
      rw [Finset.sum_comm]
      have : ∀ j ∈ (Finset.univ : Finset ι), ∑ i, ∑ k, T j i * T i k = 4 * a := by
        intro j _
        rw [Finset.sum_comm, Finset.sum_eq_single j (fun k _ hk => hTT j k (Ne.symm hk)) (by simp)]; exact hTd j
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard]; ring
    simp only [hw] at h1
    have h2 : ∑ i, 4 * w i * (4 * w i) = 16 * ∑ i, w i * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    omega
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  have par : ∀ k, ∃ z : ℤ, w k * w k = N i k * w k + 2 * z := by
    intro k
    rcases Int.even_or_odd' (w k) with ⟨t, h | h⟩ <;> rcases hN i k with h' | h' <;> rw [h, h']
    · exact ⟨2*t*t - t, by ring⟩
    · exact ⟨2*t*t + t, by ring⟩
    · exact ⟨2*t*t + t, by ring⟩
    · exact ⟨2*t*t + 3*t + 1, by ring⟩
  choose z hz using par
  have h := hsumsq
  simp only [hz, Finset.sum_add_distrib, hNw, ← Finset.mul_sum] at h
  have hev : Even ((a : ℤ) * a) := ⟨∑ k, z k, by linarith⟩
  have : Even (a : ℤ) := by simpa [Int.even_mul] using hev
  exact_mod_cast this
/-- The same statement with the conditions of recipe D for b = 0: off the diagonal T² ≤ 0 and -T² + |TN+NT| ≤ 0. -/
theorem recipe_without_loose_points (a : ℕ) (hn : Fintype.card ι = 4 * a) (ha : 0 < a)
    (T N : ι → ι → ℤ) (hTs : ∀ i j, T i j = T j i) (hNs : ∀ i j, N i j = N j i)
    (hT : ∀ i j, T i j = 1 ∨ T i j = -1) (hN : ∀ i j, N i j = 1 ∨ N i j = -1) (hN0 : ∀ i, ∑ j, N i j = 0)
    (h4 : ∀ i j, i ≠ j → ∑ k, T i k * T k j ≤ 0)
    (h4' : ∀ i j, i ≠ j → -(∑ k, T i k * T k j) + |∑ k, (T i k * N k j + N i k * T k j)| ≤ 0) : Even a := by
  have h : ∀ i j, i ≠ j → ∑ k, T i k * T k j = 0 ∧ ∑ k, (T i k * N k j + N i k * T k j) = 0 := by
    intro i j hij
    have h1 := h4 i j hij
    have h2 := h4' i j hij
    have h3 := abs_nonneg (∑ k, (T i k * N k j + N i k * T k j))
    exact ⟨by linarith, abs_eq_zero.mp (by linarith)⟩
  exact no_piece_without_loose_points a hn ha T N hTs hNs hT hN (fun i j hij => (h i j hij).1) hN0 (fun i j hij => (h i j hij).2)
#print axioms no_piece_without_loose_points
#print axioms recipe_without_loose_points
end K2nRamsey
