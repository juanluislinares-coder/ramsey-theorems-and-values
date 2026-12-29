import Doblado
set_option maxHeartbeats 3000000
open Finset BigOperators

/-! # The general family: `n = 2^i (q+1)`, `q ≡ 3 (mod 4)` a prime power -/
namespace K2nRamsey
section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The two Paley matrices of order `q+1` on the projective line. -/
def skewP : Option F → Option F → ℤ
  | none, _ => 1
  | some _, none => -1
  | some x, some y => quadraticChar F (y - x) + if x = y then 1 else 0
def symmP : Option F → Option F → ℤ
  | none, _ => 1
  | some _, none => 1
  | some x, some y => - quadraticChar F (y + x) - if y + x = 0 then 1 else 0

theorem pair_paley (h : Fintype.card F % 4 = 3) : IsPair (skewP (F := F)) (symmP (F := F)) := by
  have h2 := char_ne_two h
  have s0 (x : F) : ∑ z, quadraticChar F (z + x) = 0 := by
    rw [← quadraticChar_sum_zero h2]
    exact Fintype.sum_equiv (Equiv.addRight x) _ _ fun z => by simp
  have cc : ((Fintype.card (Option F) : ℕ) : ℤ) = Fintype.card F + 1 := by rw [Fintype.card_option]; push_cast; ring
  have anti (x y : F) : quadraticChar F (-y + x) = - quadraticChar F (-x + y) := by
    rw [← chi_neg h]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp only [skewP]
    · simp
    · simp
    · simp
    · by_cases e : x = y
      · simp [e]
      · simpa [e] using quadraticChar_dichotomy (sub_ne_zero.2 (Ne.symm e))
  · rintro (_ | x) (_ | y) <;> simp only [skewP]
    · simp
    · simp
    · simp
    · have : quadraticChar F (x - y) = - quadraticChar F (y - x) := by rw [← chi_neg h]; congr 1; ring
      by_cases e : x = y
      · simp [e]
      · simp [e, Ne.symm e, this]
  · have row (x : F) : ∑ z, skewP (F := F) none z * skewP (some x) z = 0 := by
      rw [Fintype.sum_option]
      simp only [skewP, one_mul, sum_add_distrib, sub_eq_add_neg, s0]; simp
    rintro (_ | x) (_ | y)
    · simp [skewP, cc]
    · rw [row]; simp
    · rw [sum_congr rfl fun z _ => mul_comm _ _, row]; simp
    · rw [Fintype.sum_option, cc]
      have w : ∀ z : F, skewP (some x) (some z) * skewP (some y) (some z) =
          quadraticChar F (z + -x) * quadraticChar F (z + -y) + (if x = z then quadraticChar F (z + -y) else 0)
            + (if y = z then quadraticChar F (z + -x) else 0) + (if x = z then if y = z then 1 else 0 else 0) := by
        intro z; simp only [skewP, sub_eq_add_neg]; split_ifs <;> ring
      simp only [w, sum_add_distrib, chi_two h2, sum_ite_eq, mem_univ, if_true, neg_inj, Option.some.injEq]
      by_cases e : x = y
      · subst e; simp [skewP]; ring
      · have : quadraticChar F (x + -y) = - quadraticChar F (y + -x) := by rw [← chi_neg h]; congr 1; ring
        simp [skewP, e, Ne.symm e, this]
  · rintro (_ | x) (_ | y) <;> simp only [symmP]
    · simp
    · simp
    · simp
    · by_cases e : y + x = 0
      · simp [e]
      · rcases quadraticChar_dichotomy e with a | a <;> simp [e, a]
  · rintro (_ | x) (_ | y) <;> simp only [symmP, add_comm]
  · have row (x : F) : ∑ z, symmP (F := F) none z * symmP (some x) z = 0 := by
      rw [Fintype.sum_option]
      simp only [symmP, one_mul, sum_sub_distrib, sum_neg_distrib, s0, add_eq_zero_iff_eq_neg]; simp
    rintro (_ | x) (_ | y)
    · simp [symmP, cc]
    · rw [row]; simp
    · rw [sum_congr rfl fun z _ => mul_comm _ _, row]; simp
    · rw [Fintype.sum_option, cc]
      have w : ∀ z : F, symmP (some x) (some z) * symmP (some y) (some z) =
          quadraticChar F (z + x) * quadraticChar F (z + y) + (if z = -x then quadraticChar F (z + y) else 0)
            + (if z = -y then quadraticChar F (z + x) else 0) + (if z = -x then if z = -y then 1 else 0 else 0) := by
        intro z; simp only [symmP, add_eq_zero_iff_eq_neg]; split_ifs <;> ring
      simp only [w, sum_add_distrib, chi_two h2, sum_ite_eq', mem_univ, if_true, neg_inj, Option.some.injEq]
      by_cases e : x = y
      · subst e; simp [symmP]; ring
      · simp [symmP, e, anti x y]

theorem pair_general (h : Fintype.card F % 4 = 3) (i : ℕ) : Pair (2 ^ i * (Fintype.card F + 1)) := by
  induction i with
  | zero => exact ⟨Option F, inferInstance, inferInstance, skewP, symmP, by simp, pair_paley h⟩
  | succ i ih => rw [pow_succ, mul_comm (2 ^ i), mul_assoc]; exact pair_double ih
end

/-- **Main theorem.** Let `q ≡ 3 (mod 4)` be a prime power and `n = 2^i (q+1)`. Then `R(K_{2,n}, K_{2,n}) ≥ 4n - 3`:
some coloring of `4n - 4` points has no one-colored `K_{2,n}`. -/
theorem main_lower (p e i : ℕ) (hp : p.Prime) (he : e ≠ 0) (h : p ^ e % 4 = 3) (n : ℕ) (hn : n = 2 ^ i * (p ^ e + 1)) :
    ¬ Forces n n (Fin (4 * n - 4)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p e) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p e) := Classical.decEq _
  have c : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p e he
  have pr := pair_general (F := GaloisField p e) (by rw [c]; exact h) i
  rw [c, ← hn] at pr
  have pos : 1 ≤ n := by rw [hn]; exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.succ_pos _)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨V, _, _, cV, low⟩ := pair_lower k pr
  intro f
  have le : Fintype.card (Fin (4 * (k + 1) - 4)) ≤ Fintype.card V := by rw [Fintype.card_fin, cV]; omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
  exact low (Forces.mono g f)

/-- **Exact value** when a prime `r ≡ 3 (mod 4)` divides `4n - 3` exactly once. -/
theorem main_exact (p e i : ℕ) (hp : p.Prime) (he : e ≠ 0) (h : p ^ e % 4 = 3) (n : ℕ) (hn : n = 2 ^ i * (p ^ e + 1))
    (r c : ℕ) (hr : r.Prime) (r3 : r % 4 = 3) (hc : 4 * n - 3 = r * c) (hrc : ¬ r ∣ c) : Ramsey n n (4 * n - 3) := by
  have low := main_lower p e i hp he h n hn
  have pos : 4 ≤ n := by
    have a : 3 ≤ p ^ e := by have := Nat.mod_le (p ^ e) 4; omega
    have b : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [hn]; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 4 * (k + 1) - 3 = 4 * k + 1 by omega] at hc ⊢
  exact exact_of_lower k r c (by rw [Fintype.card_fin]; omega) low (by omega) hr r3 hc hrc

#print axioms main_lower
#print axioms main_exact
end K2nRamsey
