import Mixta
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
open Finset BigOperators

/-! # `R(K_{2,114}, K_{2,114}) = 453 = 3 * 151`, with the symmetric (113, 49, 21) design of Brouwer (1983) -/
namespace K2nRamsey

theorem ofRows_bar {m : ℕ} (A : List ℕ) (c : ℕ) (hc : 2 * c + 1 = m)
    (h : ∀ x y : Fin m, x < y → ones m (A.getD x 0 ^^^ A.getD y 0) = c) (x y : Fin m) :
    ∑ z, ofRows A x z * ofRows A y z = (if x = y then (m : ℤ) - 1 else 0) + 1 := by
  split_ifs with e
  · subst e
    have : ∀ z, ofRows A x z * ofRows A x z = 1 := fun z => by rcases ofRows_one A x z with a | a <;> simp [a]
    simp [this]
  · have : ∀ z : Fin m, ofRows A x z * ofRows A y z = if Nat.testBit (A.getD x 0 ^^^ A.getD y 0) z then -1 else 1 := by
      intro z; unfold ofRows; rw [Nat.testBit_xor]
      cases Nat.testBit (A.getD x 0) z <;> cases Nat.testBit (A.getD y 0) z <;> simp
    simp only [this, sum_bits]
    have : ones m (A.getD x 0 ^^^ A.getD y 0) = c := by
      rcases lt_or_gt_of_ne e with l | l
      · exact h x y l
      · rw [Nat.xor_comm]; exact h y x l
    omega
namespace V453
/-- Rows of the design (ones = points of the block) and its columns. -/
def rowsF : List ℕ :=
  [0x147451d147451d147451d147451d1, 0x147423a28e8a3a28e8a3a28e8a3a3, 0x14740d8c3630d8c3630d8c3630d8d, 0x1474007e01f807e01f807e01f807f, 0x14742e50b942e50b942e50b942e51, 0x14745c23708dc23708dc23708dc23, 0x1474720dc83720dc83720dc83720d, 0x8e8a3a2363007eb945c23c8351d1, 0x8e88d8c01fae51708f20d47423a3, 0x8e8807eb945c23c8351d08e88d8d, 0x8e8ae51708f20d47423a2363007f, 0x8e8dc23c8351d08e88d8c01fae51, 0x8e8f20d47423a2363007eb945c23, 0x8e8d1d08e88d8c01fae51708f20d, 0x3630d8cb94720c8e8807f708d1d1, 0x363007f708d1d03632e51c8323a3, 0x3632e51c8323a201fdc234740d8d, 0x3635c234740d8cb94720c8e8807f, 0x363720c8e8807f708d1d03632e51, 0x36351d03632e51c8323a201fdc23, 0x36323a201fdc234740d8cb94720d, 0x1f807fc830d8d708a3a2b9451d1, 0x1fae51474007fc830d8d708a3a3, 0x1fdc228e8ae51474007fc830d8d, 0x1ff20c3635c228e8ae51474007f, 0x1fd1d001ff20c3635c228e8ae51, 0x1fa3a2b9451d001ff20c3635c23, 0x1f8d8d708a3a2b9451d001ff20d, 0xb942e508e8dc22363720c01fd1d1, 0xb945c22363720c01fd1d0b9423a3, 0xb94720c01fd1d0b9423a37088d8d, 0xb9451d0b9423a37088d8dc83007f, 0xb9423a37088d8dc83007f4742e51, 0xb940d8dc83007f4742e508e8dc23, 0xb94007f4742e508e8dc22363720d, 0x1708dc2201fa3a3c832e5036351d1, 0x1708f20cb940d8d4745c2201fa3a3, 0x1708d1d1708807e8e8f20cb940d8d, 0x1708a3a3c832e5036351d1708807f, 0x17088d8d4745c2201fa3a3c832e51, 0x1708807e8e8f20cb940d8d4745c23, 0x1708ae5036351d1708807e8e8f20d, 0x1c83720d708ae5001f8d8c8e8d1d1, 0x1c8351d1c835c22b94007e36323a3, 0x1c8323a3474720d708ae5001f8d8d, 0x1c830d8c8e8d1d1c835c22b94007f, 0x1c83007e36323a3474720d708ae51, 0x1c832e5001f8d8c8e8d1d1c835c23, 0x1c835c22b94007e36323a3474720d, 0x1a3a68e9a3a68e9a3a68e9a3a0000, 0x11b1c6c71b1c6c71b1c6c71b18000, 0x6a69a9a6a69a9a6a69a9a6a68000, 0xd2d34b4d2d34b4d2d34b4d2d0000, 0x5da17685da17685da17685da0000, 0xe51b946e51b946e51b946e518000, 0x1946e51b946e51b946e51b9468000, 0x12cd4b352cd4b352cd4b352cd0000, 0x5c59717a3a1717a3a68e80001716, 0xe4e39391b1b9391b1c6c60003938, 0x195965646a6e5646a69a9a0006564, 0x12d2cb4ad2d4b4ad2d34b40004b4a, 0x1a25e8965da68965da17680006896, 0x11ae46b8e51c6b8e51b94600046b8, 0x6b91ae59469ae5946e51a0001ae4, 0xd32b4cb2cd34cb2cd4b3400034ca, 0x5c5e8e85c5e8e9a3a00005c59716, 0xe4e46c6e4e46c71b18000e4e3938, 0x19591a9b9591a9a6a680019596564, 0x12d2b4b52d2b4b4d2d00012d2cb4a, 0x1a259769a2597685da0001a25e896, 0x11ae39471ae3946e5180011ae46b8, 0x6b9651a6b9651b94680006b91ae4, 0xd32cb34d32cb352cd0000d32b4ca, 0x1a3a1717a3a68e800017165c59716, 0x11b1b9391b1c6c60003938e4e3938, 0x6a6e5646a69a9a00065659596564, 0xd2d4b4ad2d34b40004b4b2d2cb4a, 0x5da68965da17680006897a25e896, 0xe51c6b8e51b94600046b91ae46b8, 0x19469ae5946e51a0001ae46b91ae4, 0x12cd34cb2cd4b3400034cad32b4ca, 0x5c5e8e9a3a00005c59717a3a1716, 0xe4e46c71b18000e4e39391b1b938, 0x19591a9a6a6800195965646a6e564, 0x12d2b4b4d2d00012d2cb4ad2d4b4a, 0x1a2597685da0001a25e8965da6896, 0x11ae3946e5180011ae46b8e51c6b8, 0x6b9651b94680006b91ae59469ae4, 0xd32cb352cd0000d32b4cb2cd34ca, 0x1a3a68e800017165c5e8e85c59716, 0x11b1c6c60003938e4e46c6e4e3938, 0x6a69a9a00065659591a9b9596564, 0xd2d34b40004b4b2d2b4b52d2cb4a, 0x5da17680006897a259769a25e896, 0xe51b94600046b91ae39471ae46b8, 0x1946e51a0001ae46b9651a6b91ae4, 0x12cd4b3400034cad32cb34d32b4ca, 0x1a3a00005c59717a3a1717a3a1716, 0x11b18000e4e39391b1b9391b1b938, 0x6a6800195965646a6e5646a6e564, 0xd2d00012d2cb4ad2d4b4ad2d4b4a, 0x5da0001a25e8965da68965da6896, 0xe5180011ae46b8e51c6b8e51c6b8, 0x194680006b91ae59469ae59469ae4, 0x12cd0000d32b4cb2cd34cb2cd34ca, 0x17165c5e8e85c5e8e9a3a1716, 0x3938e4e46c6e4e46c71b1b938, 0x65659591a9b9591a9a6a6e564, 0x4b4b2d2b4b52d2b4b4d2d4b4a, 0x6897a259769a2597685da6896, 0x46b91ae39471ae3946e51c6b8, 0x1ae46b9651a6b9651b9469ae4, 0x34cad32cb34d32cb352cd34ca]
def colsF : List ℕ :=
  [0x1ffffffffffff, 0x13333333333333200a952a54a952a, 0xaaaaaaaaaaaaaa013264c993264c, 0x155555555555554013264c993264c, 0x666666666666660064c993264c99, 0xcccccccccccccc00a952a54a952a, 0x1999999999999980064c993264c99, 0x1e1e1e1e1e1e1e0001c3870e1c387, 0x1e1e1e1e1e1e1e001c3870e1c387, 0xd2d2d2d2d2d2d2014a952a54a952, 0x14b4b4b4b4b4b4a00d1a3468d1a34, 0xb4b4b4b4b4b4b400d1a3468d1a34, 0x18787878787878601870e1c3870e1, 0x12d2d2d2d2d2d2c014a952a54a952, 0x7878787878787801870e1c3870e1, 0xcccd32cd333200cc56525a4a6a2a, 0x15554ab54aaaa0154989c9c8c8ccc, 0xaaab54ab555400aa989c9c8c8ccc, 0x19998679866660199313139391919, 0x13332cd32cccc013256525a4a6a2a, 0x6667986799980067313139391919, 0x1e1fe01fe1e0001f0f0f07070707, 0x1e1e01fe01e1e01e10f0f07070707, 0x12d2cd32cd2d2012ca6a2a2b292d2, 0xb4b54ab54b4a00b4686c64747434, 0x14b4ab54ab4b4014a686c64747434, 0x7879867987860079c1c1c1c1e1e1, 0xd2d32cd32d2c00d2a6a2a2b292d2, 0x18786798678780187c1c1c1c1e1e1, 0xcd32cd333200cccd2a9542a954aa, 0x154ab54aaaa0155544f2194d2594c, 0xab54ab555400aaaa4f2194d2594c, 0x198679866660199989a4b2984f219, 0x132cd32cccc0133332a9542a954aa, 0x67986799980066669a4b2984f219, 0x1fe01fe1e0001e1f85c0e87c0e07, 0x1e01fe01e1e01e1e185c0e87c0e07, 0x12cd32cd2d2012d2d50aa552aa552, 0xb54ab54b4a00b4b4351e8351a8b4, 0x14ab54ab4b4014b4a351e8351a8b4, 0x7986798786007878e0743e0703e1, 0xd32cd32d2c00d2d350aa552aa552, 0x18679867878018786e0743e0703e1, 0x132cd333200cccccc96a4a525692a, 0xab54aaaa0155555524c93649b24c, 0x154ab555400aaaaab24c93649b24c, 0x67986666019999984d926c932499, 0xcd32cccc0133333296a4a525692a, 0x198679998006666664d926c932499, 0x1e01fe1e0001e1e1fc0761390dc07, 0x1fe01e1e01e1e1e1c0761390dc07, 0xd32cd2d2012d2d2ca92d494a4ad2, 0x14ab54b4a00b4b4b51b40da2691b4, 0xb54ab4b4014b4b4b1b40da2691b4, 0x18679878600787878721b80fc0761, 0x12cd32d2c00d2d2d2a92d494a4ad2, 0x7986787801878786721b80fc0761, 0xcd333200cccd32cd48aa995512aa, 0x154aaaa015554ab559133226664cc, 0xab555400aaab54ab9133226664cc, 0x19866660199986799266644cc8999, 0x132cccc013332cd3348aa995512aa, 0x6799980066679867266644cc8999, 0x1fe1e0001e1fe01ee219cc23b807, 0x1e01e1e01e1e01fe0e219cc23b807, 0x12cd2d2012d2cd32c554caa895552, 0xb54b4a00b4b54ab48cd511ba2334, 0x14ab4b4014b4ab54a8cd511ba2334, 0x79878600787986783b807710ce61, 0xd32d2c00d2d32cd2554caa895552, 0x186787801878679863b807710ce61, 0x1333200cccd32cccca5295a94a52a, 0xaaaa015554ab5554ca4a633909cc, 0x1555400aaab54aaaaca4a633909cc, 0x6666019998679999909cc6525319, 0xcccc013332cd3332a5295a94a52a, 0x19998006667986667909cc6525319, 0x1e1e0001e1fe01e1e738431ce3087, 0x1e1e01e1e01fe1e0738431ce3087, 0xd2d2012d2cd32d2d295294a56a52, 0x14b4a00b4b54ab4b54631ad08c6b4, 0xb4b4014b4ab54b4b4631ad08c6b4, 0x187860078798678781ce708639c61, 0x12d2c00d2d32cd2d3295294a56a52, 0x78780187867987861ce708639c61, 0x13200cccd32cd32cd514d24b28aaa, 0xaa015554ab54ab5465964924d34c, 0x15400aaab54ab54aa65964924d34c, 0x6601999867986798cb249269a619, 0xcc013332cd32cd33514d24b28aaa, 0x19800666798679866cb249269a619, 0x1e0001e1fe01fe01e38e38e186187, 0x1e01e1e01fe01fe038e38e186187, 0xd2012d2cd32cd32c9651555514d2, 0x14a00b4b54ab54ab5a28a38c34d34, 0xb4014b4ab54ab54ba28a38c34d34, 0x186007879867986790c38e38e3861, 0x12c00d2d32cd32cd29651555514d2, 0x78018786798679870c38e38e3861, 0xcccd32cd3332cc03f80fe03f80, 0x15554ab54aaab55fc000fffc000, 0xaaab54ab5554abfc000fffc000, 0x1999867986667980007ffe0007f, 0x13332cd32cccd3203f80fe03f80, 0x666798679998660007ffe0007f, 0x1e1fe01fe1e01e0000001fffff, 0x1e1e01fe01e1fe00000001fffff, 0x12d2cd32cd2d32dfc07f0003f80, 0xb4b54ab54b4ab403fff01fc000, 0x14b4ab54ab4b54a03fff01fc000, 0x78798679878679fff80000007f, 0xd2d32cd32d2cd3fc07f0003f80, 0x187867986787987fff80000007f]
theorem transp : ∀ x y : Fin 113, Nat.testBit (rowsF.getD x 0) y = Nat.testBit (colsF.getD y 0) x := by decide +kernel
theorem rowsF0 : ∀ x y : Fin 113, 0 ≤ x.val → x.val < 6 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF1 : ∀ x y : Fin 113, 6 ≤ x.val → x.val < 13 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF2 : ∀ x y : Fin 113, 13 ≤ x.val → x.val < 20 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF3 : ∀ x y : Fin 113, 20 ≤ x.val → x.val < 28 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF4 : ∀ x y : Fin 113, 28 ≤ x.val → x.val < 36 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF5 : ∀ x y : Fin 113, 36 ≤ x.val → x.val < 45 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF6 : ∀ x y : Fin 113, 45 ≤ x.val → x.val < 56 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF7 : ∀ x y : Fin 113, 56 ≤ x.val → x.val < 69 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF8 : ∀ x y : Fin 113, 69 ≤ x.val → x.val < 88 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF9 : ∀ x y : Fin 113, 88 ≤ x.val → x.val < 113 → x < y → ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by decide +kernel
theorem rowsF_all (x y : Fin 113) (h : x < y) : ones 113 (rowsF.getD x 0 ^^^ rowsF.getD y 0) = 56 := by
  by_cases h0 : x.val < 6
  · exact rowsF0 x y (by omega) h0 h
  by_cases h1 : x.val < 13
  · exact rowsF1 x y (by omega) h1 h
  by_cases h2 : x.val < 20
  · exact rowsF2 x y (by omega) h2 h
  by_cases h3 : x.val < 28
  · exact rowsF3 x y (by omega) h3 h
  by_cases h4 : x.val < 36
  · exact rowsF4 x y (by omega) h4 h
  by_cases h5 : x.val < 45
  · exact rowsF5 x y (by omega) h5 h
  by_cases h6 : x.val < 56
  · exact rowsF6 x y (by omega) h6 h
  by_cases h7 : x.val < 69
  · exact rowsF7 x y (by omega) h7 h
  by_cases h8 : x.val < 88
  · exact rowsF8 x y (by omega) h8 h
  exact rowsF9 x y (by omega) x.isLt h
theorem colsF0 : ∀ x y : Fin 113, 0 ≤ x.val → x.val < 6 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF1 : ∀ x y : Fin 113, 6 ≤ x.val → x.val < 13 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF2 : ∀ x y : Fin 113, 13 ≤ x.val → x.val < 20 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF3 : ∀ x y : Fin 113, 20 ≤ x.val → x.val < 28 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF4 : ∀ x y : Fin 113, 28 ≤ x.val → x.val < 36 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF5 : ∀ x y : Fin 113, 36 ≤ x.val → x.val < 45 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF6 : ∀ x y : Fin 113, 45 ≤ x.val → x.val < 56 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF7 : ∀ x y : Fin 113, 56 ≤ x.val → x.val < 69 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF8 : ∀ x y : Fin 113, 69 ≤ x.val → x.val < 88 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF9 : ∀ x y : Fin 113, 88 ≤ x.val → x.val < 113 → x < y → ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by decide +kernel
theorem colsF_all (x y : Fin 113) (h : x < y) : ones 113 (colsF.getD x 0 ^^^ colsF.getD y 0) = 56 := by
  by_cases h0 : x.val < 6
  · exact colsF0 x y (by omega) h0 h
  by_cases h1 : x.val < 13
  · exact colsF1 x y (by omega) h1 h
  by_cases h2 : x.val < 20
  · exact colsF2 x y (by omega) h2 h
  by_cases h3 : x.val < 28
  · exact colsF3 x y (by omega) h3 h
  by_cases h4 : x.val < 36
  · exact colsF4 x y (by omega) h4 h
  by_cases h5 : x.val < 45
  · exact colsF5 x y (by omega) h5 h
  by_cases h6 : x.val < 56
  · exact colsF6 x y (by omega) h6 h
  by_cases h7 : x.val < 69
  · exact colsF7 x y (by omega) h7 h
  by_cases h8 : x.val < 88
  · exact colsF8 x y (by omega) h8 h
  exact colsF9 x y (by omega) x.isLt h
end V453

instance : Fact (Nat.Prime 113) := ⟨by norm_num⟩

theorem lower_453 : ¬ Forces 114 114 ((ZMod 113 ⊕ ZMod 113) ⊕ (ZMod 113 ⊕ ZMod 113)) := by
  have c : Fintype.card (ZMod 113) = 113 := ZMod.card 113
  have := design_lower (L := ZMod 113) (by rw [c]) (fun x y => ofRows (m := 113) V453.rowsF x y)
    (fun x y => ofRows_one _ _ _)
    (fun x y => by rw [c]; exact ofRows_bar V453.rowsF 56 (by norm_num) V453.rowsF_all x y)
    (fun x y => by
      rw [c]
      have t : ∀ a b : Fin 113, ofRows (m := 113) V453.rowsF a b = ofRows (m := 113) V453.colsF b a := fun a b => by
        unfold ofRows; rw [V453.transp a b]
      have := ofRows_bar V453.colsF 56 (by norm_num) V453.colsF_all x y
      simp only [← t] at this
      exact this)
  rw [c] at this; exact this

theorem ramsey_K2_114_eq_453 : Ramsey 114 114 453 :=
  exact_of_lower 113 3 151 (by simp [ZMod.card]) lower_453 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms ramsey_K2_114_eq_453
end K2nRamsey
