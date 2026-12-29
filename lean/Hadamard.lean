import Ruedas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
set_option maxHeartbeats 3000000
open Finset BigOperators

/-! # An infinite family of exact values of `R(K_{2,n}, K_{2,n})`
The coloring built from a skew and a symmetric Hadamard matrix of order `n` (`core_lower`, `pair_lower`)
was found first by a computer search. Here: a proof, the finite fields with `q ≡ 3 (mod 4)` elements,
the doubling, and the exact values with the upper bound `upper`. -/
namespace K2nRamsey

section Core
variable {K : Type} [Fintype K] [DecidableEq K]
open Matrix

/-- The four blocks. -/
def UU (P : Matrix K K ℤ) : Matrix (K ⊕ K) (K ⊕ K) ℤ := fromBlocks 0 P (-P) 0
def VV (E : Matrix K K ℤ) : Matrix (K ⊕ K) (K ⊕ K) ℤ := fromBlocks E 1 1 (-E)
def MM (P E : Matrix K K ℤ) : Matrix ((K ⊕ K) ⊕ (K ⊕ K)) ((K ⊕ K) ⊕ (K ⊕ K)) ℤ :=
  fromBlocks (UU P + VV E) (UU P - VV E) (UU P - VV E) (UU P + VV E)

theorem MM_sq (P E : Matrix K K ℤ) :
    MM P E * MM P E = fromBlocks
      ((UU P * UU P + UU P * UU P) + (VV E * VV E + VV E * VV E))
      ((UU P * UU P + UU P * UU P) - (VV E * VV E + VV E * VV E))
      ((UU P * UU P + UU P * UU P) - (VV E * VV E + VV E * VV E))
      ((UU P * UU P + UU P * UU P) + (VV E * VV E + VV E * VV E)) := by
  unfold MM; rw [fromBlocks_multiply]; congr 1 <;> noncomm_ring

/-- **The coloring.** `P` is skew, `±1` off the diagonal, with zero row sums and `P Pᵀ = kI - J`;
`E` is symmetric, `±1`, with `E² = (k+1)I - J`. No relation between `P` and `E` is needed. -/
theorem core_lower (k : ℕ) (hk : Fintype.card K = k) (P E : Matrix K K ℤ)
    (skew : ∀ x y, P x y = - P y x) (P1 : ∀ x y, x ≠ y → P x y = 1 ∨ P x y = -1) (P0 : ∀ x, ∑ y, P x y = 0)
    (PP : ∀ x y, ∑ z, P x z * P y z = (if x = y then (k : ℤ) else 0) - 1)
    (symm : ∀ x y, E x y = E y x) (E1 : ∀ x y, E x y = 1 ∨ E x y = -1)
    (EE : ∀ x y, ∑ z, E x z * E y z = (if x = y then (k : ℤ) + 1 else 0) - 1) :
    ¬ Forces (k + 1) (k + 1) ((K ⊕ K) ⊕ (K ⊕ K)) := by
  have Pd (x) : P x x = 0 := by have := skew x x; omega
  have P2 (x y) : (P * P) x y = 1 - (if x = y then (k : ℤ) else 0) := by
    rw [mul_apply, sum_congr rfl fun z _ => by rw [skew z y, mul_neg], sum_neg_distrib, PP]; ring
  have E2 (x y) : (E * E) x y = (if x = y then (k : ℤ) + 1 else 0) - 1 := by
    rw [mul_apply, sum_congr rfl fun z _ => by rw [symm z y], EE]
  have U2 : UU P * UU P = fromBlocks (-(P * P)) 0 0 (-(P * P)) := by
    unfold UU; rw [fromBlocks_multiply]; congr 1 <;> simp
  have V2 : VV E * VV E = fromBlocks (E * E + 1) 0 0 (E * E + 1) := by
    unfold VV; rw [fromBlocks_multiply]; congr 1 <;> simp [add_comm]
    exact neg_neg _
  have ne (t : ℤ) (h : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by rcases h with a | a <;> simp [a]
  have mm : ∀ x y, MM P E x y = MM P E y x := by
    rintro ((x | x) | (x | x)) ((y | y) | (y | y)) <;>
      simp [MM, UU, VV, one_apply, symm x y, skew x y, eq_comm (a := x)]
  refine lower_of_matrix k (by simp [hk]; ring) (MM P E) ?_ mm ?_ ?_
  · rintro ((x | x) | (x | x)) ((y | y) | (y | y)) <;>
      simp only [MM, UU, VV, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        add_apply, sub_apply, neg_apply, zero_apply, zero_add, zero_sub, one_apply, sub_neg_eq_add] <;>
      first
      | exact E1 _ _
      | exact ne _ (E1 _ _)
      | (by_cases h : x = y
         · subst h; simp [Pd]
         · rcases P1 x y h with a | a <;> simp [h, a])
  · rintro ((x | x) | (x | x)) <;>
      simp [MM, UU, VV, Fintype.sum_sum_type, sum_add_distrib, sum_sub_distrib, P0] <;> ring
  · intro x y hxy
    have : ∑ z, MM P E x z * MM P E y z = (MM P E * MM P E) x y := by
      rw [mul_apply]; exact sum_congr rfl fun z _ => by rw [mm y z]
    rw [this, MM_sq, U2, V2]
    rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        add_apply, sub_apply, neg_apply, zero_apply, P2, E2, one_apply] <;>
      by_cases h : x = y <;>
      first
      | (subst h; exact absurd rfl hxy)
      | (simp [h]; done)
      | (simp [h]; linarith)
end Core

/-- From a coloring to the exact value, with the upper bound `upper`. -/
theorem exact_of_lower {V : Type} [Fintype V] [DecidableEq V] (k p q : ℕ) (hV : Fintype.card V = 4 * k)
    (low : ¬ Forces (k + 1) (k + 1) V) (h3 : 3 ≤ k) (pp : p.Prime) (p3 : p % 4 = 3)
    (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q) : Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  refine ⟨upper k p q h3 pp p3 hp hq (Fintype.card_fin _), fun M hM => ?_⟩
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card V := by rw [Fintype.card_fin, hV]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact low (Forces.mono f hM)

section Paley
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem char_ne_two (h : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro e
  have := FiniteField.even_card_of_char_two e
  omega

theorem chi_neg (h : Fintype.card F % 4 = 3) (x : F) : quadraticChar F (-x) = - quadraticChar F x := by
  have : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]; simp [h]
  rw [← neg_one_mul, map_mul, this, neg_one_mul]

theorem chi_sq (x : F) : quadraticChar F x * quadraticChar F x = if x = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · rw [← sq, quadraticChar_sq_one h]

/-- The classical correlation sum. -/
theorem chi_corr (h : ringChar F ≠ 2) (c : F) (hc : c ≠ 0) :
    ∑ z : F, quadraticChar F z * quadraticChar F (z + c) = -1 := by
  have e : ∀ z : F, quadraticChar F z * quadraticChar F (z + c) =
      quadraticChar F (1 + c * z⁻¹) - if z = 0 then 1 else 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have : z * (z + c) = z ^ 2 * (1 + c * z⁻¹) := by field_simp
      rw [← map_mul, this, map_mul, quadraticChar_sq_one' hz]; simp [hz]
  have g : ∑ z : F, quadraticChar F (1 + c * z⁻¹) = ∑ z : F, quadraticChar F z := by
    refine Fintype.sum_equiv (((Equiv.inv F).trans (Equiv.mulLeft₀ c hc)).trans (Equiv.addLeft 1)) _ _ fun z => ?_
    simp
  simp only [e, sum_sub_distrib, g, quadraticChar_sum_zero h]; simp

theorem chi_two (h : ringChar F ≠ 2) (a b : F) :
    ∑ z : F, quadraticChar F (z + a) * quadraticChar F (z + b) = (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  have t : ∑ z : F, quadraticChar F (z + a) * quadraticChar F (z + b) =
      ∑ z : F, quadraticChar F z * quadraticChar F (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun z => ?_
    simp only [Equiv.coe_addRight]; congr 2; ring
  rw [t]
  by_cases ab : a = b
  · subst ab
    simp only [sub_self, add_zero, chi_sq, if_true]
    have : ∀ z : F, (if z = 0 then (0:ℤ) else 1) = 1 - if z = 0 then 1 else 0 := fun z => by split_ifs <;> simp
    simp only [this, sum_sub_distrib]; simp
  · rw [if_neg ab, chi_corr h _ (sub_ne_zero.2 (Ne.symm ab))]; norm_num

/-- **Every finite field with `q ≡ 3 (mod 4)` elements gives a coloring of `4q` points
without a one-colored `K_{2,q+1}`.** -/
theorem field_lower (h : Fintype.card F % 4 = 3) :
    ¬ Forces (Fintype.card F + 1) (Fintype.card F + 1) ((F ⊕ F) ⊕ (F ⊕ F)) := by
  have h2 := char_ne_two h
  refine core_lower (Fintype.card F) rfl (fun x y => quadraticChar F (y - x))
    (fun x y => quadraticChar F (y + x) + if y + x = 0 then 1 else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y; rw [← chi_neg h]; congr 1; ring
  · intro x y hxy; exact quadraticChar_dichotomy (sub_ne_zero.2 (Ne.symm hxy))
  · intro x
    rw [← quadraticChar_sum_zero h2]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by simp
  · intro x y
    simp only [sub_eq_add_neg, chi_two h2, neg_inj]
  · intro x y; simp only [add_comm]
  · intro x y
    by_cases e : y + x = 0
    · simp [e]
    · simpa [e] using quadraticChar_dichotomy e
  · intro x y
    have w : ∀ z : F, (quadraticChar F (z + x) + if z + x = 0 then 1 else 0) * (quadraticChar F (z + y) + if z + y = 0 then 1 else 0)
        = quadraticChar F (z + x) * quadraticChar F (z + y) + (if z = -x then quadraticChar F (z + y) else 0)
          + (if z = -y then quadraticChar F (z + x) else 0) + (if z = -x then if z = -y then 1 else 0 else 0) := by
      intro z
      simp only [add_eq_zero_iff_eq_neg]
      split_ifs <;> ring
    simp only [w, sum_add_distrib, chi_two h2, sum_ite_eq', mem_univ, if_true, neg_inj]
    by_cases e : x = y
    · subst e; simp
    · have : quadraticChar F (-y + x) = - quadraticChar F (-x + y) := by rw [← chi_neg h]; congr 1; ring
      simp [e, this]

/-- The exact value when a prime `p ≡ 3 (mod 4)` divides `4q+1` exactly once. -/
theorem field_exact (h : Fintype.card F % 4 = 3) (p c : ℕ) (pp : p.Prime) (p3 : p % 4 = 3)
    (hp : 4 * Fintype.card F + 1 = p * c) (hq : ¬ p ∣ c) :
    Ramsey (Fintype.card F + 1) (Fintype.card F + 1) (4 * Fintype.card F + 1) :=
  exact_of_lower (Fintype.card F) p c (by simp; ring) (field_lower h) (by omega) pp p3 hp hq
end Paley

/-- **Exact values for all primes `q ≡ 23 (mod 36)`.** -/
theorem prime_family (q : ℕ) (hq : q.Prime) (h : q % 36 = 23) : Ramsey (q + 1) (q + 1) (4 * q + 1) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have c : Fintype.card (ZMod q) = q := ZMod.card q
  have := field_exact (F := ZMod q) (by rw [c]; omega) 3 (48 * (q / 36) + 31) (by norm_num) (by norm_num)
    (by rw [c]; omega) (by omega)
  rwa [c] at this

/-- **Infinitely many exact values** `R(K_{2,n}, K_{2,n}) = 4n - 3`. -/
theorem infinitely_many : {n : ℕ | Ramsey n n (4 * n - 3)}.Infinite := by
  haveI : NeZero (36 : ℕ) := ⟨by norm_num⟩
  have u : IsUnit (23 : ZMod 36) := by
    rw [show (23 : ZMod 36) = ((23 : ℕ) : ZMod 36) by norm_num, ZMod.isUnit_iff_coprime]; norm_num
  have inf := Nat.infinite_setOf_prime_and_eq_mod u
  refine (inf.image (f := fun q => q + 1) (fun a _ b _ e => by simpa using e)).mono ?_
  rintro _ ⟨q, ⟨hq, e⟩, rfl⟩
  have : q % 36 = 23 := by
    have : (q : ZMod 36) = ((23 : ℕ) : ZMod 36) := by rw [e]; norm_num
    exact (ZMod.natCast_eq_natCast_iff' q 23 36).1 this
  have := prime_family q hq this
  simpa [show 4 * (q + 1) - 3 = 4 * q + 1 by omega] using this

theorem ramsey_K2_48_eq_189 : Ramsey 48 48 189 := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have := field_exact (F := ZMod 47) (by rw [ZMod.card]) 7 27 (by norm_num) (by norm_num) (by rw [ZMod.card]) (by norm_num)
  rwa [ZMod.card] at this
theorem ramsey_K2_72_eq_285 : Ramsey 72 72 285 := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have := field_exact (F := ZMod 71) (by rw [ZMod.card]) 3 95 (by norm_num) (by norm_num) (by rw [ZMod.card]) (by norm_num)
  rwa [ZMod.card] at this

#print axioms core_lower
#print axioms field_exact
#print axioms prime_family
#print axioms infinitely_many
#print axioms ramsey_K2_48_eq_189
#print axioms ramsey_K2_72_eq_285
end K2nRamsey
