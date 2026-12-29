import Doblado
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open Finset BigOperators

/-! # A pair of order 76 and `R(K_{2,76}, K_{2,76}) = 301 = 7 * 43` -/
namespace K2nRamsey

/-- Number of ones among the first `m` bits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, w => w % 2 + ones m (w / 2)

theorem sum_bits (m : ℕ) : ∀ w : ℕ, ∑ z : Fin m, (if Nat.testBit w z then (-1 : ℤ) else 1) = m - 2 * ones m w := by
  induction m with
  | zero => intro w; simp [ones]
  | succ m ih =>
    intro w
    rw [Fin.sum_univ_succ]
    have : ∀ z : Fin m, Nat.testBit w (z.succ : ℕ) = Nat.testBit (w / 2) z := fun z => by
      simp [Fin.val_succ, Nat.testBit_succ]
    simp only [this, ih]
    simp only [Fin.val_zero, Nat.testBit_zero, ones, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> push_cast <;> (try simp) <;> ring

/-- The sign matrix of a list of rows written in binary: `-1` on the ones. -/
def ofRows {m : ℕ} (A : List ℕ) (x y : Fin m) : ℤ := if Nat.testBit (A.getD x 0) y then -1 else 1

theorem ofRows_one {m : ℕ} (A : List ℕ) (x y : Fin m) : ofRows A x y = 1 ∨ ofRows A x y = -1 := by
  unfold ofRows; split_ifs <;> simp

theorem ofRows_mul {m : ℕ} (A : List ℕ) (h : ∀ x y : Fin m, x ≠ y → 2 * ones m (A.getD x 0 ^^^ A.getD y 0) = m) (x y : Fin m) :
    ∑ z, ofRows A x z * ofRows A y z = if x = y then (Fintype.card (Fin m) : ℤ) else 0 := by
  split_ifs with e
  · subst e
    have : ∀ z, ofRows A x z * ofRows A x z = 1 := fun z => by rcases ofRows_one A x z with a | a <;> simp [a]
    simp [this]
  · have : ∀ z : Fin m, ofRows A x z * ofRows A y z = if Nat.testBit (A.getD x 0 ^^^ A.getD y 0) z then -1 else 1 := by
      intro z; unfold ofRows; rw [Nat.testBit_xor]
      cases Nat.testBit (A.getD x 0) z <;> cases Nat.testBit (A.getD y 0) z <;> simp
    simp only [this, sum_bits]
    have := h x y e; omega

/-- Skew matrix of order 76 (Szekeres, `q = 37`). -/
def rowsH : List ℕ :=
  [0x0, 0x7ffffffffd, 0x8fd9a640e9e94575a19, 0x1fb34c81dbd28aeb431, 0x3f669903b7a515d6861, 0x7ecd3207674a2bad0c5, 0xfd9a640ec694575a18d, 0xfb34c81d8d28aeb431d, 0xf669903b1a515d6863d, 0xecd320763ca2bad0c79, 0xd9a640ec794575a18f5, 0xb34c81d8fa8aeb431e9, 0x669903b1fd15d6863d1, 0xcd320763f22bad0c7a5, 0x9a640ec7ec575a18f49, 0x34c81d8fd8aeb431e95, 0x69903b1fb15d6863d29, 0xd320763f62bad0c7a51, 0xa640ec7ecd75a18f4a1, 0x4c81d8fd9aeb431e945, 0x9903b1fb35d6863d289, 0x320763f66bad0c7a515, 0x640ec7ecd75a18f4a29, 0xc81d8fd9a6b431e9455, 0x903b1fb34d6863d28ad, 0x20763f669ad0c7a515d, 0x40ec7ecd35a18f4a2b9, 0x81d8fd9a63431e94575, 0x3b1fb34ce863d28ae9, 0x763f669950c7a515d5, 0xec7ecd32218f4a2bad, 0x1d8fd9a64431e945759, 0x3b1fb34c8063d28aeb5, 0x763f669900c7a515d69, 0xec7ecd32018f4a2bad1, 0xd8fd9a640b1e94575a1, 0xb1fb34c81e3d28aeb41, 0x63f669903c7a515d685, 0xc7ecd32070f4a2bad0d, 0xc2d7514bc47ecd32073, 0x85aea29788fd9a640e7, 0xb5d452f19fb34c81cb, 0x16ba8a5e33f66990393, 0x2d7514bc67ecd320723, 0x5aea2978c7d9a640e47, 0xb5d452f187b34c81c8f, 0x6ba8a5e30f66990391f, 0xd7514bc616cd320723f, 0xaea2978c2d9a640e47f, 0x5d452f185b34c81c8ff, 0xba8a5e30b66990391fb, 0x7514bc616cd320723f7, 0xea2978c2d1a640e47ef, 0xd452f185ab4c81c8fdb, 0xa8a5e30b5e990391fb3, 0x514bc616bd320723f67, 0xa2978c2d72640e47ecf, 0x452f185aecc81c8fd9b, 0x8a5e30b5d190391fb37, 0x14bc616bab20723f66b, 0x2978c2d75640e47ecd3, 0x52f185aea481c8fd9a7, 0xa5e30b5d410391fb34f, 0x4bc616ba8a0723f669b, 0x978c2d75140e47ecd33, 0x2f185aea281c8fd9a67, 0x5e30b5d450391fb34cb, 0xbc616ba8a0723f66993, 0x78c2d75148e47ecd323, 0xf185aea291c8fd9a643, 0xe30b5d452b91fb34c83, 0xc616ba8a5f23f669903, 0x8c2d7514be47ecd3207, 0x185aea297c8fd9a640f, 0x30b5d452f11fb34c81f, 0x616ba8a5e23f669903b]
/-- Symmetric matrix of order 76 (Paley II, `q = 37`). -/
def rowsS : List ℕ :=
  [0x4000000000, 0x4d0ef70b29343bdc2c8, 0x9a1dee16526877b8590, 0x343bdc2ca8d0ef70b22, 0x6877b85951a1dee1644, 0xd0ef70b2a343bdc2c88, 0xa1dee1654a877b85912, 0x43bdc2ca990ef70b226, 0x877b8595321dee1644c, 0xef70b2a683bdc2c89a, 0x1dee1654d077b859134, 0x3bdc2ca9a0ef70b2268, 0x77b8595341dee1644d0, 0xef70b2a683bdc2c89a0, 0xdee1654d0b7b8591342, 0xbdc2ca9a1af70b22686, 0x7b85953439ee1644d0e, 0xf70b2a6873dc2c89a1c, 0xee1654d0ebb8591343a, 0xdc2ca9a1db70b226876, 0xb8595343bae1644d0ee, 0x70b2a68779c2c89a1de, 0xe1654d0ef38591343bc, 0xc2ca9a1deb0b226877a, 0x8595343bda1644d0ef6, 0xb2a6877b82c89a1dee, 0x1654d0ef70591343bdc, 0x2ca9a1dee0b226877b8, 0x595343bdc1644d0ef70, 0xb2a6877b82c89a1dee0, 0x654d0ef70991343bdc2, 0xca9a1dee13226877b84, 0x95343bdc2a44d0ef70a, 0x2a6877b85889a1dee16, 0x54d0ef70b11343bdc2c, 0xa9a1dee16226877b858, 0x5343bdc2c84d0ef70b2, 0xa6877b85909a1dee164, 0xfffffffffc000000001, 0xb2f108f4dd343bdc2ca, 0x65e211e9be6877b8594, 0xcbc423d374d0ef70b2a, 0x978847a6eda1dee1654, 0x2f108f4ddf43bdc2ca8, 0x5e211e9bb6877b85952, 0xbc423d37650ef70b2a6, 0x78847a6ece1dee1654c, 0xf108f4dd943bdc2ca9a, 0xe211e9bb2c77b859534, 0xc423d3765cef70b2a68, 0x8847a6ecbddee1654d0, 0x108f4dd97fbdc2ca9a0, 0x211e9bb2f77b8595342, 0x423d3765e6f70b2a686, 0x847a6ecbc5ee1654d0e, 0x8f4dd978fdc2ca9a1c, 0x11e9bb2f17b8595343a, 0x23d3765e2770b2a6876, 0x47a6ecbc46e1654d0ee, 0x8f4dd97885c2ca9a1de, 0x1e9bb2f10f8595343bc, 0x3d3765e2170b2a6877a, 0x7a6ecbc4261654d0ef6, 0xf4dd9788442ca9a1dee, 0xe9bb2f108c595343bdc, 0xd3765e211cb2a6877b8, 0xa6ecbc423d654d0ef70, 0x4dd978847eca9a1dee0, 0x9bb2f108f595343bdc2, 0x3765e211ef2a6877b84, 0x6ecbc423d654d0ef70a, 0xdd978847a4a9a1dee16, 0xbb2f108f4d5343bdc2c, 0x765e211e9ea6877b858, 0xecbc423d354d0ef70b2, 0xd978847a6e9a1dee164]

theorem orthH : ∀ x y : Fin 76, x ≠ y → 2 * ones 76 (rowsH.getD x 0 ^^^ rowsH.getD y 0) = 76 := by decide +kernel
theorem orthS : ∀ x y : Fin 76, x ≠ y → 2 * ones 76 (rowsS.getD x 0 ^^^ rowsS.getD y 0) = 76 := by decide +kernel
theorem skewH : ∀ x y : Fin 76, ofRows rowsH x y + ofRows rowsH y x = if x = y then 2 else 0 := by decide +kernel
theorem symmS : ∀ x y : Fin 76, ofRows rowsS x y = ofRows rowsS y x := by decide +kernel

theorem pair_76 : Pair 76 :=
  ⟨Fin 76, inferInstance, inferInstance, ofRows rowsH, ofRows rowsS, by simp,
    ⟨ofRows_one _, skewH, ofRows_mul _ orthH, ofRows_one _, symmS, ofRows_mul _ orthS⟩⟩

theorem ramsey_K2_76_eq_301 : Ramsey 76 76 301 :=
  pair_exact 75 7 43 pair_76 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_76_eq_301
end K2nRamsey
