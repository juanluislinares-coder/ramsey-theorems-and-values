import Ruedas
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Finset BigOperators
namespace K2nRamsey
/-- The sign function of a set of residues written in binary: `-1` on the set. -/
def sg {m : ℕ} (A : ℕ) (x : ZMod m) : ℤ := if Nat.testBit A x.val then -1 else 1
theorem sg_one {m : ℕ} (A : ℕ) (x : ZMod m) : sg A x = 1 ∨ sg A x = -1 := by
  unfold sg; split_ifs <;> simp
#print axioms four_wheels
#print axioms integral_root

/-! ### `R(K_{2,60}, K_{2,60}) = 237` = 79 * 3, group `Z/58` -/
namespace N60
def A : ℕ := 0x1442fe5ad3fa114
def B : ℕ := 0x1863bb3741cbc4a
def D : ℕ := 0x3e0e2eb6498a52b
theorem even : ∀ x : ZMod 58, sg A (-x) = sg A x := by decide +kernel
theorem zeroA : ∑ x : ZMod 58, sg A x = 0 := by decide +kernel
theorem zeroB : ∑ x : ZMod 58, sg B x = 0 := by decide +kernel
theorem zeroD : ∑ x : ZMod 58, sg D x = 0 := by decide +kernel
theorem paf : ∀ j : ZMod 58, j ≠ 0 →
    corr (sg A) (sg A) j + 2 * corr (sg B) (sg B) j + corr (sg D) (sg D) j ≤ -4 := by decide +kernel
end N60
theorem ramsey_K2_60_eq_237 : Ramsey 60 60 237 :=
  exact_wheels 59 79 3 (by rw [ZMod.card]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (sg N60.A) (sg N60.B) (sg N60.D) (sg_one _) (sg_one _) (sg_one _) N60.even N60.zeroA N60.zeroB N60.zeroD N60.paf
#print axioms ramsey_K2_60_eq_237

/-! ### `R(K_{2,78}, K_{2,78}) = 309` = 103 * 3, group `Z/76` -/
namespace N78
def A : ℕ := 0x422d4f4cbfa65e56885
def B : ℕ := 0xd6e43c91e7f99219550
def D : ℕ := 0xf04d073b743b8ea6076
theorem even : ∀ x : ZMod 76, sg A (-x) = sg A x := by decide +kernel
theorem zeroA : ∑ x : ZMod 76, sg A x = 0 := by decide +kernel
theorem zeroB : ∑ x : ZMod 76, sg B x = 0 := by decide +kernel
theorem zeroD : ∑ x : ZMod 76, sg D x = 0 := by decide +kernel
theorem paf : ∀ j : ZMod 76, j ≠ 0 →
    corr (sg A) (sg A) j + 2 * corr (sg B) (sg B) j + corr (sg D) (sg D) j ≤ -4 := by decide +kernel
end N78
theorem ramsey_K2_78_eq_309 : Ramsey 78 78 309 :=
  exact_wheels 77 103 3 (by rw [ZMod.card]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (sg N78.A) (sg N78.B) (sg N78.D) (sg_one _) (sg_one _) (sg_one _) N78.even N78.zeroA N78.zeroB N78.zeroD N78.paf
#print axioms ramsey_K2_78_eq_309
end K2nRamsey
