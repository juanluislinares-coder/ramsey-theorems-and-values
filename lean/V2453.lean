import Brouwer
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open Finset BigOperators

/-! # `R(K_{2,614}, K_{2,614}) = 2453 = 11 * 223`: Brouwer's design for `q = 17`, `k = 613` -/
namespace K2nRamsey
namespace V2453
/-- Halves of a Hadamard matrix of order 36 (ones stand for `-1`). -/
def eRows : List ℕ := [0x3462cd18b, 0x28c5aa317, 0x118b6462f, 0x62da18be, 0x22da28be8, 0x5b4617d1, 0x1b4627d18, 0x2d18af462, 0x1a316e8c5, 0x173a1a316, 0x2e741462d, 0x39d0518b6, 0x1d05d8b68, 0x3a0b916d1, 0x20b9d6d18, 0x2e75b462, 0x5ce968c5]
def aRows : List ℕ := [0x2316c8c5f, 0xc5b4317d, 0x18b6862fa, 0x316d0c5f4, 0xb68c2fa3, 0x16d185f46, 0x2da30be8c, 0x368c4fa31, 0x3fffe0000, 0xb9d1d18b, 0x1ce838c5b, 0x33a0b316d, 0x2741762da, 0xe82fc5b4, 0x341732da3, 0x282e75b46, 0x105cfb68c, 0x173bda31]
def e (i : ZMod 17) (t : Fin 34) : ℤ := if Nat.testBit (eRows.getD i.val 0) t then -1 else 1
def a (i : Fin 18) (t : Fin 34) : ℤ := if Nat.testBit (aRows.getD i 0) t then -1 else 1
theorem halves : Halves (17 : ℤ) e a where
  e1 i t := by unfold e; split_ifs <;> simp
  a1 i t := by unfold a; split_ifs <;> simp
  ee := by decide +kernel
  aa := by decide +kernel
  ea := by decide +kernel
  e0 := by decide +kernel
  a0 := by decide +kernel
end V2453
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 613) := ⟨by norm_num⟩

theorem lower_2453 : ¬ Forces 614 614 ((ZMod 613 ⊕ ZMod 613) ⊕ (ZMod 613 ⊕ ZMod 613)) := by
  have h2 : ringChar (ZMod 17) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have := brouwer_lower (K := ZMod 17) (L := ZMod 613) h2 (by simp [ZMod.card]) (by simp [ZMod.card]) (by simp [ZMod.card])
    V2453.e V2453.a (by rw [ZMod.card]; exact V2453.halves)
  rw [ZMod.card] at this; exact this

theorem ramsey_K2_614_eq_2453 : Ramsey 614 614 2453 :=
  exact_of_lower 613 11 223 (by simp [ZMod.card]) lower_2453 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_614_eq_2453
end K2nRamsey
