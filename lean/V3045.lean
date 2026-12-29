import Brouwer
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open Finset BigOperators

/-! # `R(K_{2,762}, K_{2,762}) = 3045 = 3 * 1015`: Brouwer's design for `q = 19`, `k = 761` -/
namespace K2nRamsey
namespace V3045
/-- Halves of a Hadamard matrix of order 40 (ones stand for `-1`). -/
def eRows : List ℕ := [0xf50ccf50c, 0x3a864fa864, 0x350c9f50c9, 0x2a193ea193, 0x14327d4327, 0x10c9ed0c9e, 0x327ac327a, 0x24f50e4f50, 0x9ea1c9ea1, 0x3ffff, 0x30af30f50c, 0x579b3a864, 0xaf36350c9, 0x15e6c2a193, 0x2bcd814327, 0x2f36110c9e, 0x3cd850327a, 0x1b0af24f50, 0x3615e09ea1]
def aRows : List ℕ := [0x27a8667a86, 0x1ea195ea19, 0x3d4327d432, 0x2864f6864f, 0x2193d6193d, 0x64f5464f5, 0xc9ea4c9ea, 0x193d4593d4, 0x327a8727a8, 0x13d4353d43, 0x18579a7a86, 0x215e69ea19, 0x2bcdbd432, 0x179b0a864f, 0x1e6c2a193d, 0x39b0a864f5, 0x336158c9ea, 0x26c2b993d4, 0xd857b27a8, 0x2c2bc93d43]
def e (i : ZMod 19) (t : Fin 38) : ℤ := if Nat.testBit (eRows.getD i.val 0) t then -1 else 1
def a (i : Fin 20) (t : Fin 38) : ℤ := if Nat.testBit (aRows.getD i 0) t then -1 else 1
theorem halves : Halves (19 : ℤ) e a where
  e1 i t := by unfold e; split_ifs <;> simp
  a1 i t := by unfold a; split_ifs <;> simp
  ee := by decide +kernel
  aa := by decide +kernel
  ea := by decide +kernel
  e0 := by decide +kernel
  a0 := by decide +kernel
end V3045
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 761) := ⟨by norm_num⟩

theorem lower_3045 : ¬ Forces 762 762 ((ZMod 761 ⊕ ZMod 761) ⊕ (ZMod 761 ⊕ ZMod 761)) := by
  have h2 : ringChar (ZMod 19) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have := brouwer_lower (K := ZMod 19) (L := ZMod 761) h2 (by simp [ZMod.card]) (by simp [ZMod.card]) (by simp [ZMod.card])
    V3045.e V3045.a (by rw [ZMod.card]; exact V3045.halves)
  rw [ZMod.card] at this; exact this

theorem ramsey_K2_762_eq_3045 : Ramsey 762 762 3045 :=
  exact_of_lower 761 3 1015 (by simp [ZMod.card]) lower_3045 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_762_eq_3045
end K2nRamsey
