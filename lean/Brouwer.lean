import Mixta
set_option maxHeartbeats 2000000
open Finset BigOperators

/-! # Brouwer's symmetric design (1983) in sign form, and the values 2453 and 3045
`rows_law`: the sign matrix `F = J - 2N` of the design satisfies `F Fᵀ = (k-1) I + J`, `k = 2 q² + 2 q + 1`.
`cols_law`: a square sign matrix with that law and constant row sums also satisfies `Fᵀ F = (k-1) I + J`.
`brouwer_lower`: with the conference core of a field of `k` elements this gives `R(K_{2,k+1}, K_{2,k+1}) ≥ 4k+1`. -/
namespace K2nRamsey
open Matrix

/-- Columns follow from rows. -/
theorem cols_law {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (hc : Fintype.card A = Fintype.card B)
    (F : A → B → ℤ) (n r : ℤ) (hn : 0 < n) (hr : r ≠ 0) (row : ∀ x, ∑ z, F x z = r)
    (ff : ∀ x y, ∑ z, F x z * F y z = (if x = y then n else 0) + 1) (x y : B) :
    ∑ z, F z x * F z y = (if x = y then n else 0) + 1 := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq hc
  let M : Matrix B B ℚ := fun i j => (F (e.symm i) j : ℚ)
  let J : Matrix B B ℚ := fun _ _ => 1
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h1 : M * Mᵀ = (n : ℚ) • (1 : Matrix B B ℚ) + J := by
    ext i j
    have := ff (e.symm i) (e.symm j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, M, J, smul_eq_mul]
    have h : (∑ z, (F (e.symm i) z : ℚ) * (F (e.symm j) z : ℚ)) = (((if e.symm i = e.symm j then n else 0) + 1 : ℤ) : ℚ) := by
      rw [← this]; push_cast; rfl
    rw [h]; by_cases hij : i = j <;> simp [hij]
  have h2 : M * J = (r : ℚ) • J := by
    ext i j
    have := row (e.symm i)
    simp only [Matrix.mul_apply, Matrix.smul_apply, M, J, smul_eq_mul, mul_one]
    exact_mod_cast this
  have jt : Jᵀ = J := rfl
  have h2' : J * Mᵀ = (r : ℚ) • J := by
    have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_smul, jt] at this
  -- a right inverse of `M`
  have h3 : M * ((n : ℚ)⁻¹ • (Mᵀ - (r : ℚ)⁻¹ • J)) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, h1, h2, smul_smul, inv_mul_cancel₀ hrq, one_smul, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hnq.ne', one_smul]
  have h4 := Matrix.mul_eq_one_comm.1 h3
  have h5 : Mᵀ * M - (r : ℚ)⁻¹ • (J * M) = (n : ℚ) • 1 := by
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul] at h4
    rw [← h4, smul_smul, mul_inv_cancel₀ hnq.ne', one_smul]
  -- column sums
  have h6 (i j : B) : (∑ z, M z i * M z j) - (r : ℚ)⁻¹ * ∑ z, M z j = if i = j then (n : ℚ) else 0 := by
    have := congrFun (congrFun h5 i) j
    simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J] using this
  have h7 (i j : B) : ∑ z, M z i = ∑ z, M z j := by
    have a := h6 i j
    have b := h6 j i
    have c : ∑ z, M z i * M z j = ∑ z, M z j * M z i := sum_congr rfl fun z _ => mul_comm _ _
    have d : (r : ℚ)⁻¹ * ∑ z, M z i = (r : ℚ)⁻¹ * ∑ z, M z j := by
      by_cases hij : i = j
      · rw [hij]
      · rw [if_neg hij] at a; rw [if_neg (Ne.symm hij)] at b; linarith
    exact mul_left_cancel₀ (inv_ne_zero hrq) d
  have h8 (j : B) : ∑ z, M z j = r := by
    have s1 : ∑ i, ∑ z, M z i = (Fintype.card B : ℚ) * r := by
      rw [sum_comm]
      have : ∀ z, ∑ i, M z i = (r : ℚ) := fun z => by have := row (e.symm z); simp only [M]; exact_mod_cast this
      simp [this]
    have s2 : ∑ i, ∑ z, M z i = (Fintype.card B : ℚ) * ∑ z, M z j := by
      rw [sum_congr rfl fun i _ => h7 i j]; simp
    have p : (Fintype.card B : ℚ) ≠ 0 := by have : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨j⟩; positivity
    exact mul_left_cancel₀ p (s2.symm.trans s1)
  have h9 := h6 x y
  rw [h8, inv_mul_cancel₀ hrq] at h9
  have t : ∑ z, M z x * M z y = ((∑ z, F z x * F z y : ℤ) : ℚ) := by
    push_cast; exact Fintype.sum_equiv e.symm _ _ fun z => rfl
  rw [t] at h9
  have u : ((∑ z, F z x * F z y : ℤ) : ℚ) = (((if x = y then n else 0) + 1 : ℤ) : ℚ) := by
    push_cast at h9 ⊢; linarith
  exact_mod_cast u

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The `q + 1` parallel classes of the affine plane: the line of the class `c` through a point. -/
def line : Option K → K × K → K
  | none, p => p.1
  | some m, p => p.2 - m * p.1

/-- Two points lie on exactly one common line. -/
theorem line_one (p p' : K × K) (h : p ≠ p') : ∃ c, ∀ d, line d p = line d p' ↔ d = c := by
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
  by_cases e : a = a'
  · subst e
    refine ⟨none, ?_⟩
    rintro (_ | m)
    · simp [line]
    · have : b ≠ b' := fun e => h (by rw [e])
      simp [line, this]
  · refine ⟨some ((b - b') / (a - a')), ?_⟩
    have s : a - a' ≠ 0 := sub_ne_zero.2 e
    rintro (_ | m)
    · simp [line, e]
    · simp only [line, Option.some.injEq]
      rw [eq_div_iff s]
      constructor <;> intro g <;> linear_combination -g

/-- A conference matrix with one line and one column more than the field. -/
def conf : Option K → Option K → ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some x, some y => quadraticChar K (y - x)

theorem conf_diag (c : Option K) : conf c c = 0 := by rcases c with _ | c <;> simp [conf]

theorem conf_one (c d : Option K) (h : c ≠ d) : conf c d = 1 ∨ conf c d = -1 := by
  rcases c with _ | c <;> rcases d with _ | d
  · exact absurd rfl h
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact quadraticChar_dichotomy (sub_ne_zero.2 fun e => h (by rw [e]))

theorem conf_orth (h2 : ringChar K ≠ 2) (c d : Option K) (h : c ≠ d) : ∑ z, conf c z * conf d z = 0 := by
  have s (x : K) : ∑ y, quadraticChar K (y - x) = 0 := by
    rw [← quadraticChar_sum_zero h2]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by simp
  rcases c with _ | c <;> rcases d with _ | d
  · exact absurd rfl h
  · simp only [Fintype.sum_option, conf, s, zero_mul, mul_zero, one_mul, mul_one, zero_add]
  · simp only [Fintype.sum_option, conf, s, zero_mul, mul_zero, one_mul, mul_one, zero_add]
  · have n : c ≠ d := fun e => h (by rw [e])
    simp only [Fintype.sum_option, conf, sub_eq_add_neg, chi_two h2, neg_inj, n, if_false]; norm_num

variable {R T : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

/-- The two parts of a normalized Hadamard matrix of order `2q+2`, without its first two columns and its first row. -/
structure Halves (q : ℤ) (e : K → T → ℤ) (a : R → T → ℤ) : Prop where
  e1 : ∀ i t, e i t = 1 ∨ e i t = -1
  a1 : ∀ i t, a i t = 1 ∨ a i t = -1
  ee : ∀ i j, ∑ t, e i t * e j t = if i = j then 2 * q else -2
  aa : ∀ i j, ∑ t, a i t * a j t = if i = j then 2 * q else -2
  ea : ∀ i j, ∑ t, e i t * a j t = 0
  e0 : ∀ i, ∑ t, e i t = 2
  a0 : ∀ i, ∑ t, a i t = 0

/-- The design of Brouwer with signs: `-1` on the block. -/
def design (e : K → T → ℤ) (a : R → T → ℤ) : (K × K) ⊕ (Option K × R) → Unit ⊕ (Option K × T) → ℤ
  | .inl _, .inl _ => -1
  | .inl p, .inr (c, t) => e (line c p) t
  | .inr _, .inl _ => 1
  | .inr (d, i), .inr (c, t) => if d = c then 1 else conf d c * a i t

theorem design_one {q : ℤ} {e : K → T → ℤ} {a : R → T → ℤ} (h : Halves q e a) (x y) : design e a x y = 1 ∨ design e a x y = -1 := by
  rcases x with p | ⟨d, i⟩ <;> rcases y with u | ⟨c, t⟩
  · exact Or.inr rfl
  · exact h.e1 _ _
  · exact Or.inl rfl
  · simp only [design]
    split_ifs with g
    · exact Or.inl rfl
    · rcases conf_one d c g with u | u <;> rcases h.a1 i t with v | v <;> simp [u, v]

section rows
variable {q : ℤ} (hq : (Fintype.card K : ℤ) = q) (hT : (Fintype.card T : ℤ) = 2 * q) {e : K → T → ℤ} {a : R → T → ℤ} (h : Halves q e a)
include hq hT h

/-- A block of `2q` columns, two rows of the second kind. -/
theorem block_two (d d' c : Option K) (i j : R) :
    ∑ t, (if d = c then 1 else conf d c * a i t) * (if d' = c then 1 else conf d' c * a j t) =
      if d = c ∧ d' = c then 2 * q else conf d c * conf d' c * (if i = j then 2 * q else -2) := by
  by_cases g : d = c <;> by_cases g' : d' = c
  · simp [g, g', hT]
  · subst g; simp [g', conf_diag, ← mul_sum, h.a0]
  · subst g'; simp [g, conf_diag, ← mul_sum, h.a0]
  · simp only [g, g', if_false, false_and]
    rw [← h.aa, mul_sum]; exact sum_congr rfl fun t _ => by ring

theorem rows_law (h2 : ringChar K ≠ 2) (x y) :
    ∑ z, design e a x z * design e a y z = (if x = y then 2 * q ^ 2 + 2 * q else 0) + 1 := by
  have co : (Fintype.card (Option K) : ℤ) = q + 1 := by rw [Fintype.card_option]; push_cast; rw [hq]
  rcases x with p | ⟨d, i⟩ <;> rcases y with p' | ⟨d', j⟩ <;>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, univ_unique, sum_singleton, design]
  · simp only [h.ee, Sum.inl.injEq]
    by_cases g : p = p'
    · subst g; simp only [if_true, sum_const, card_univ, nsmul_eq_mul, co]; ring
    · obtain ⟨c, hc⟩ := line_one p p' g
      simp only [hc, if_neg g]
      have : ∀ d : Option K, (if d = c then 2 * q else -2) = -2 + if d = c then 2 * q + 2 else 0 := fun d => by split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, co, sum_ite_eq', mem_univ, if_true]; ring
  · have : ∀ c, ∑ t, e (line c p) t * (if d' = c then 1 else conf d' c * a j t) = if d' = c then 2 else 0 := by
      intro c
      split_ifs with g
      · simp [h.e0]
      · rw [show ∑ t, e (line c p) t * (conf d' c * a j t) = conf d' c * ∑ t, e (line c p) t * a j t by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring, h.ea, mul_zero]
    simp only [this, sum_ite_eq, mem_univ, if_true, reduceCtorEq, if_false]; norm_num
  · have : ∀ c, ∑ t, (if d = c then 1 else conf d c * a i t) * e (line c p') t = if d = c then 2 else 0 := by
      intro c
      split_ifs with g
      · simp [h.e0]
      · rw [show ∑ t, conf d c * a i t * e (line c p') t = conf d c * ∑ t, e (line c p') t * a i t by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring, h.ea, mul_zero]
    simp only [this, sum_ite_eq, mem_univ, if_true, reduceCtorEq, if_false]; norm_num
  · simp only [block_two hq hT h, Sum.inr.injEq, Prod.mk.injEq]
    by_cases g : d = d'
    · subst g
      have : ∀ c, (if d = c ∧ d = c then 2 * q else conf d c * conf d c * (if i = j then 2 * q else -2)) =
          (if i = j then 2 * q else -2) + if d = c then 2 * q - (if i = j then 2 * q else -2) else 0 := by
        intro c
        by_cases u : d = c
        · simp [u]
        · rcases conf_one d c u with v | v <;> simp [u, v]
      simp only [this, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, co, sum_ite_eq, mem_univ, if_true, true_and]
      split_ifs <;> ring
    · have : ∀ c, (if d = c ∧ d' = c then 2 * q else conf d c * conf d' c * (if i = j then 2 * q else -2)) =
          conf d c * conf d' c * (if i = j then 2 * q else -2) := by
        intro c; rw [if_neg]; rintro ⟨rfl, u⟩; exact g u.symm
      simp only [this, ← sum_mul, conf_orth h2 d d' g, g, false_and, if_false]; ring

theorem rows_sum (x) : ∑ z, design e a x z = 2 * q + 1 := by
  have co : (Fintype.card (Option K) : ℤ) = q + 1 := by rw [Fintype.card_option]; push_cast; rw [hq]
  rcases x with p | ⟨d, i⟩ <;> simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, univ_unique, sum_singleton, design]
  · simp only [h.e0, sum_const, card_univ, nsmul_eq_mul, co]; ring
  · have : ∀ c, ∑ t, (if d = c then 1 else conf d c * a i t) = if d = c then 2 * q else 0 := by
      intro c
      split_ifs with g
      · simp [hT]
      · rw [← mul_sum, h.a0, mul_zero]
    simp only [this, sum_ite_eq, mem_univ, if_true]; ring
end rows

/-- **General theorem.** `q` elements in `K` (odd), a Hadamard matrix of order `2q+2` (its two halves) and a field of
`k = 2q²+2q+1` elements: a coloring of `4k` points without a one-colored `K_{2,k+1}`. -/
theorem brouwer_lower {L : Type} [Field L] [Fintype L] [DecidableEq L] (h2 : ringChar K ≠ 2)
    (hR : Fintype.card R = Fintype.card K + 1) (hT : Fintype.card T = 2 * Fintype.card K)
    (hL : Fintype.card L = 2 * Fintype.card K ^ 2 + 2 * Fintype.card K + 1)
    (e : K → T → ℤ) (a : R → T → ℤ) (h : Halves (Fintype.card K : ℤ) e a) :
    ¬ Forces (Fintype.card L + 1) (Fintype.card L + 1) ((L ⊕ L) ⊕ (L ⊕ L)) := by
  have hT' : (Fintype.card T : ℤ) = 2 * (Fintype.card K : ℤ) := by exact_mod_cast hT
  have c1 : Fintype.card L = Fintype.card ((K × K) ⊕ (Option K × R)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, hR, hL]; ring
  have c2 : Fintype.card L = Fintype.card (Unit ⊕ (Option K × T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_unit, hT, hL]; ring
  let u := Fintype.equivOfCardEq c1
  let v := Fintype.equivOfCardEq c2
  have n : (Fintype.card L : ℤ) - 1 = 2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ) := by rw [hL]; push_cast; ring
  have p : 0 < Fintype.card K := Fintype.card_pos
  have hu : ∀ x y, (if u x = u y then (2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ)) else 0) =
      if x = y then 2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ) else 0 := fun x y => by simp only [u.injective.eq_iff]
  have hv : ∀ x y, (if v x = v y then (2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ)) else 0) =
      if x = y then 2 * (Fintype.card K : ℤ) ^ 2 + 2 * (Fintype.card K : ℤ) else 0 := fun x y => by simp only [v.injective.eq_iff]
  have m4 : Fintype.card L % 4 = 1 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (Fintype.card K)
    have : Fintype.card L = 4 * t + 1 := by rw [hL]; nlinarith
    omega
  refine design_lower m4 (fun x y => design e a (u x) (v y)) (fun x y => design_one h _ _) ?_ ?_
  · intro x y
    rw [n, ← hu x y,
      ← rows_law rfl hT' h h2]
    exact Fintype.sum_equiv v _ _ fun z => rfl
  · intro x y
    rw [n, ← hv x y,
      ← cols_law (c1.symm.trans c2) (design e a) _ (2 * (Fintype.card K : ℤ) + 1) (by positivity) (by positivity)
        (rows_sum rfl hT' h) (rows_law rfl hT' h h2)]
    exact Fintype.sum_equiv u _ _ fun z => rfl

#print axioms brouwer_lower
end K2nRamsey
