import Hadamard
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
open Finset BigOperators

/-! # Pairs (skew Hadamard, symmetric Hadamard), doubling, powers of two, and `253` -/
namespace K2nRamsey

/-- A skew and a symmetric Hadamard matrix on the same index set. -/
structure IsPair {W : Type} [Fintype W] [DecidableEq W] (H S : W → W → ℤ) : Prop where
  h1 : ∀ x y, H x y = 1 ∨ H x y = -1
  hs : ∀ x y, H x y + H y x = if x = y then 2 else 0
  hh : ∀ x y, ∑ z, H x z * H y z = if x = y then (Fintype.card W : ℤ) else 0
  s1 : ∀ x y, S x y = 1 ∨ S x y = -1
  ss : ∀ x y, S x y = S y x
  sq : ∀ x y, ∑ z, S x z * S y z = if x = y then (Fintype.card W : ℤ) else 0

/-- There is a pair of order `n`. -/
def Pair (n : ℕ) : Prop := ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H S : W → W → ℤ),
  Fintype.card W = n ∧ IsPair H S

theorem sum_ne {W : Type} [Fintype W] [DecidableEq W] (o : W) (f : W → ℤ) :
    ∑ z : {z // z ≠ o}, f z = ∑ z, f z - f o := by
  rw [← Finset.sum_subtype (univ.erase o) (by simp) f, ← add_sum_erase univ f (mem_univ o)]; ring

/-- **The construction.** A pair of order `k+1` gives a coloring of `4k` points. -/
theorem pair_lower (k : ℕ) (h : Pair (k + 1)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 4 * k ∧ ¬ Forces (k + 1) (k + 1) V := by
  obtain ⟨W, _, _, H, S, hc, p⟩ := h
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o⟩ := this
  have cK : Fintype.card {z // z ≠ o} = k := by simp [hc]
  have hoo : H o o = 1 := by have := p.hs o o; simp at this; omega
  have sg1 (t : ℤ) (ht : t = 1 ∨ t = -1) : t * t = 1 := by rcases ht with a | a <;> simp [a]
  have pm (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
    rcases ha with a | a <;> rcases hb with b | b <;> simp [a, b]
  have Hd (x) : H x x = 1 := by have := p.hs x x; simp at this; omega
  have Ho (x) (hx : x ≠ o) : H x o = - H o x := by have := p.hs x o; rw [if_neg hx] at this; linarith
  have cW : (Fintype.card W : ℤ) = k + 1 := by rw [hc]; push_cast; ring
  refine ⟨_, inferInstance, inferInstance, ?_, core_lower (K := {z // z ≠ o}) k cK
    (fun x y => H o x * H x y * H o y - if x = y then 1 else 0)
    (fun x y => S o o * (S o x * S x y * S o y)) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [cK]; ring
  · intro x y
    have a := p.hs x y
    by_cases e : x = y
    · subst e; simp [Hd, sg1 _ (p.h1 o x)]
    · have e' : (x : W) ≠ y := fun t => e (Subtype.ext t)
      rw [if_neg e'] at a
      simp only [if_neg e, if_neg (Ne.symm e)]
      linear_combination (H o x * H o y) * a
  · intro x y e; simp only [if_neg e, sub_zero]; exact pm _ _ (pm _ _ (p.h1 _ _) (p.h1 _ _)) (p.h1 _ _)
  · intro x
    rw [sum_sub_distrib, sum_ne o (fun y => H o x * H x y * H o y)]
    have : ∑ z, H o x * H x z * H o z = 0 := by
      simp only [mul_assoc, ← mul_sum, p.hh, if_neg x.2, mul_zero]
    rw [this, hoo, Ho x x.2]; simp; linear_combination sg1 _ (p.h1 o x)
  · intro x y
    have w : ∀ z : {z // z ≠ o}, (H o x * H x z * H o z - if x = z then 1 else 0) * (H o y * H y z * H o z - if y = z then 1 else 0)
        = (H o x * H o y) * (H x z * H y z) - (if x = z then H o y * H y z * H o z else 0)
          - (if y = z then H o x * H x z * H o z else 0) + (if x = z then if y = z then 1 else 0 else 0) := by
      intro z; have := sg1 _ (p.h1 o z)
      split_ifs <;> linear_combination (H o x * H o y * H x z * H y z) * this
    simp only [w, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
    rw [sum_ne o (fun z => H x z * H y z), p.hh, Ho x x.2, Ho y y.2, cW]
    have a := p.hs x y
    have b := sg1 _ (p.h1 o x); have c := sg1 _ (p.h1 o y)
    by_cases e : x = y
    · subst e; simp [Hd]; linear_combination ((k : ℤ) + 1 - H o x * H o x - 1 - 2) * b
    · have e' : (x : W) ≠ y := fun t => e (Subtype.ext t)
      rw [if_neg e'] at a
      simp only [if_neg e, if_neg e', if_neg (Ne.symm e)]
      linear_combination (-(H o x * H o y)) * a - b * (H o y * H o y) - c
  · intro x y; simp only [p.ss x y]; ring
  · intro x y; exact pm _ _ (p.s1 _ _) (pm _ _ (pm _ _ (p.s1 _ _) (p.s1 _ _)) (p.s1 _ _))
  · intro x y
    have w : ∀ z : {z // z ≠ o}, S o o * (S o x * S x z * S o z) * (S o o * (S o y * S y z * S o z))
        = (S o x * S o y) * (S x z * S y z) := by
      intro z; have a := sg1 _ (p.s1 o z); have b := sg1 _ (p.s1 o o)
      linear_combination (S o x * S x z * S o y * S y z * (S o z * S o z)) * b + (S o x * S x z * S o y * S y z) * a
    simp only [w, ← mul_sum]
    rw [sum_ne o (fun z => S x z * S y z), p.sq, p.ss x o, p.ss y o, cW]
    have b := sg1 _ (p.s1 o x); have c := sg1 _ (p.s1 o y)
    by_cases e : x = y
    · subst e; simp; linear_combination ((k : ℤ) + 1 - S o x * S o x - 1) * b
    · have e' : (x : W) ≠ y := fun t => e (Subtype.ext t)
      simp only [if_neg e, if_neg e']; linear_combination (-(S o y * S o y)) * b - c

/-- Order one. -/
theorem pair_one : Pair 1 :=
  ⟨Unit, inferInstance, inferInstance, fun _ _ => 1, fun _ _ => 1, rfl, by constructor <;> simp⟩

/-- Doubling. -/
theorem pair_double {n : ℕ} (h : Pair n) : Pair (2 * n) := by
  obtain ⟨W, _, _, H, S, hc, p⟩ := h
  have ne (t : ℤ) (h : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by rcases h with a | a <;> simp [a]
  have tr (x y) : ∑ z, H z x * H z y = if x = y then (Fintype.card W : ℤ) else 0 := by
    have w : ∀ z, H z x * H z y = H x z * H y z - (if z = x then 2 * H y z else 0) - (if z = y then 2 * H x z else 0)
        + (if z = x then if z = y then 4 else 0 else 0) := by
      intro z
      have a := p.hs z x; have b := p.hs z y
      have a' : H z x = (if z = x then 2 else 0) - H x z := by linarith
      have b' : H z y = (if z = y then 2 else 0) - H y z := by linarith
      rw [a', b']; split_ifs <;> ring
    simp only [w, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, p.hh]
    have a := p.hs x y
    by_cases e : x = y
    · subst e; simp at a ⊢; linarith
    · rw [if_neg e] at a; simp only [if_neg e]; linarith
  refine ⟨W ⊕ W, inferInstance, inferInstance,
    fun a b => match a, b with
      | .inl x, .inl y => H x y | .inl x, .inr y => H x y | .inr x, .inl y => - H y x | .inr x, .inr y => H y x,
    fun a b => match a, b with
      | .inl x, .inl y => S x y | .inl x, .inr y => S x y | .inr x, .inl y => S x y | .inr x, .inr y => - S x y,
    by simp [hc]; ring, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (x | x) (y | y) <;> first | exact p.h1 _ _ | exact ne _ (p.h1 _ _)
  · rintro (x | x) (y | y)
    · simpa using p.hs x y
    · simp
    · simp
    · simpa [eq_comm] using p.hs y x
  · rintro (x | x) (y | y) <;> simp only [Fintype.sum_sum_type, Fintype.card_sum]
    · simp only [p.hh]; by_cases e : x = y <;> simp [e]
    · simp only [mul_neg, sum_neg_distrib]; simp
    · simp only [neg_mul, sum_neg_distrib]; simp
    · simp only [neg_mul, mul_neg, neg_neg, tr]; by_cases e : x = y <;> simp [e]
  · rintro (x | x) (y | y) <;> first | exact p.s1 _ _ | exact ne _ (p.s1 _ _)
  · rintro (x | x) (y | y) <;> simp only [p.ss x y]
  · rintro (x | x) (y | y) <;> simp only [Fintype.sum_sum_type, Fintype.card_sum]
    · simp only [p.sq]; by_cases e : x = y <;> simp [e]
    · simp only [mul_neg, sum_neg_distrib]; simp
    · simp only [neg_mul, sum_neg_distrib]; simp
    · simp only [neg_mul, mul_neg, neg_neg, p.sq]; by_cases e : x = y <;> simp [e]

theorem pair_pow (m : ℕ) : Pair (2 ^ m) := by
  induction m with
  | zero => exact pair_one
  | succ m ih => rw [pow_succ, mul_comm]; exact pair_double ih

/-- Exact value from a pair. -/
theorem pair_exact (k p q : ℕ) (h : Pair (k + 1)) (h3 : 3 ≤ k) (pp : p.Prime) (p3 : p % 4 = 3)
    (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q) : Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  obtain ⟨V, _, _, cV, low⟩ := pair_lower k h
  exact exact_of_lower k p q cV low h3 pp p3 hp hq

/-- **Powers of two:** `R(K_{2,n}, K_{2,n}) = 4n - 3` for `n = 2^(110t+6)`. -/
theorem pow_exact (t : ℕ) : Ramsey (2 ^ (110 * t + 6)) (2 ^ (110 * t + 6)) (4 * 2 ^ (110 * t + 6) - 3) := by
  have m : 4 * 2 ^ (110 * t + 6) % 121 = 14 := by
    have a : (2 ^ 110) ^ t ≡ 1 ^ t [MOD 121] := Nat.ModEq.pow t (by decide)
    have b : 4 * 2 ^ (110 * t + 6) = (2 ^ 110) ^ t * 256 := by rw [pow_add, pow_mul]; ring
    rw [b]; have := a.mul_right 256; rw [one_pow] at this; exact this
  have pos : 64 ≤ 2 ^ (110 * t + 6) := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (110 * t + 6) = k + 1 := ⟨2 ^ (110 * t + 6) - 1, by omega⟩
  have pr := pair_pow (110 * t + 6)
  rw [hk] at pr m pos ⊢
  have := pair_exact k 11 ((4 * k + 1) / 11) pr (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
  rwa [show 4 * (k + 1) - 3 = 4 * k + 1 by omega]

theorem ramsey_K2_64_eq_253 : Ramsey 64 64 253 := by simpa using pow_exact 0

/-- **Infinitely many exact values with `n` even**, given by a formula. -/
theorem infinitely_many_even : {n : ℕ | Even n ∧ Ramsey n n (4 * n - 3)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 2 ^ (110 * t + 6)) ?_ ?_
  · intro a b e; have := Nat.pow_right_injective (le_refl 2) e; omega
  · intro t; exact ⟨⟨2 ^ (110 * t + 5), by simp only [pow_succ]; ring⟩, pow_exact t⟩

#print axioms pair_lower
#print axioms pair_double
#print axioms pow_exact
#print axioms ramsey_K2_64_eq_253
#print axioms infinitely_many_even
end K2nRamsey
