import Mathlib
open Matrix

/-! # The row law (idea of the AI assistant GPT): what each row of `F` must satisfy, power by power -/
namespace K2nRamsey
variable {n : Type} [Fintype n] [DecidableEq n]

/-- If `F * F = k I - G + k J` and `F` commutes with `J`, then `F G^j F = k G^j - G^(j+1) + k G^j J` for all `j`. -/
theorem row_law (F G J : Matrix n n ℤ) (k : ℤ) (h : F * F = k • (1 : Matrix n n ℤ) - G + k • J) (hJ : F * J = J * F) (j : ℕ) :
    F * G ^ j * F = k • G ^ j - G ^ (j + 1) + k • (G ^ j * J) := by
  have g : G = k • (1 : Matrix n n ℤ) + k • J - F * F := by rw [h]; abel
  have c : Commute F G := by
    rw [g]
    exact (((Commute.one_right F).smul_right k).add_right ((show Commute F J from hJ).smul_right k)).sub_right
      ((Commute.refl F).mul_right (Commute.refl F))
  have cj : F * G ^ j = G ^ j * F := (c.pow_right j).eq
  rw [cj, mul_assoc, h, mul_add, mul_sub, mul_smul_comm, mul_one, mul_smul_comm, pow_succ]

/-- The form used in the search: with `J` all ones and rows of `G` adding to `k`, row `i` of a symmetric `F` satisfies
`f_i G^j f_i = k (G^j)_ii - (G^(j+1))_ii + k^(j+1)`. -/
theorem row_test (F G : Matrix n n ℤ) (k : ℤ) (sym : F.IsSymm) (r : ℤ) (hr : ∀ x, ∑ y, F x y = r) (hg : ∀ x, ∑ y, G x y = k)
    (h : F * F = k • (1 : Matrix n n ℤ) - G + k • (Matrix.of fun _ _ => 1)) (i : n) (j : ℕ) :
    ∑ x, ∑ y, F i x * (G ^ j) x y * F i y = k * (G ^ j) i i - (G ^ (j + 1)) i i + k ^ (j + 1) := by
  have hJ : F * (Matrix.of fun _ _ => (1 : ℤ)) = (Matrix.of fun _ _ => (1 : ℤ)) * F := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, one_mul, hr]
    rw [← hr b]; exact Finset.sum_congr rfl fun y _ => sym.apply y b
  have p (m : ℕ) (x : n) : ∑ y, (G ^ m) x y = k ^ m := by
    induction m generalizing x with
    | zero => simp [Matrix.one_apply]
    | succ m ih =>
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum, ih, ← Finset.sum_mul, hg]
  have e := congrFun (congrFun (row_law F G _ k h hJ j) i) i
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one, p] at e
  rw [show k ^ (j + 1) = k * k ^ j by ring, ← e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [sym.apply i y]

#print axioms row_law
#print axioms row_test
end K2nRamsey
