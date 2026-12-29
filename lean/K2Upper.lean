import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
open Finset BigOperators Matrix

/-! # Diagonal Ramsey numbers of `K_{2,n}`: `133`, `141` and `165` for `n = 34, 36, 42`

A red/blue coloring of the complete graph on `V` is a symmetric function `r : V → V → Bool`
(`true` = red); its diagonal is never used. A red `K_{2,n}` exists iff some two vertices have at least
`n` common red neighbors, whatever the color of the edge between them, and likewise for blue. -/
namespace K2nRamsey

/-- Common red neighbors of `x` and `y`. -/
def redCommon {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = true ∧ r y z = true)).card

/-- Common blue neighbors of `x` and `y`. -/
def blueCommon {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = false ∧ r y z = false)).card

/-- Every coloring of the complete graph on `V` has a red `K_{2,a}` or a blue `K_{2,b}`. -/
def Forces (a b : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ r : V → V → Bool, (∀ x y, r x y = r y x) →
    ∃ x y, x ≠ y ∧ (a ≤ redCommon r x y ∨ b ≤ blueCommon r x y)

/-- `R(K_{2,a}, K_{2,b}) = N`: `N` is the least number of vertices that forces one of the two graphs. -/
def Ramsey (a b N : ℕ) : Prop := IsLeast {M : ℕ | Forces a b (Fin M)} N

/-- If a set of vertices forces one of the graphs, so does every set that contains a copy of it. -/
theorem Forces.mono {a b : ℕ} {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (h : Forces a b V) : Forces a b W := by
  intro r hr
  obtain ⟨x, y, hxy, hb⟩ := h (fun u v => r (f u) (f v)) (fun u v => hr _ _)
  refine ⟨f x, f y, f.injective.ne hxy, ?_⟩
  rcases hb with hb | hb
  · refine Or.inl (hb.trans ?_)
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨f.injective.ne hz.1, f.injective.ne hz.2.1, hz.2.2⟩
  · refine Or.inr (hb.trans ?_)
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨f.injective.ne hz.1, f.injective.ne hz.2.1, hz.2.2⟩

/-- A symmetric matrix of order `4k + 2` over a field whose kernel is its own image forces `-1` to be a square. -/
theorem neg_one_square {F : Type} [Field F] {V : Type} [Fintype V] [DecidableEq V] (C : Matrix V V F)
    (sym : ∀ i j, C i j = C j i) (k : ℕ) (hV : Fintype.card V = 4 * k + 2)
    (ker : ∀ x : V → F, C *ᵥ x = 0 ↔ ∃ y, x = C *ᵥ y) : IsSquare (-1 : F) := by
  -- C² = 0
  have CC (i j : V) : ∑ v, C i v * C j v = 0 := by
    have h := congrFun ((ker (C *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩) i
    rw [mulVec_single_one] at h
    simp only [mulVec, dotProduct, col_apply, Pi.zero_apply] at h
    rw [← h]
    exact sum_congr rfl fun v _ => by rw [sym j v]
  -- the rank is 2k + 1
  have rk : C.rank = 2 * k + 1 := by
    have e : LinearMap.range C.mulVecLin = LinearMap.ker C.mulVecLin := by
      ext x
      rw [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply, ker]
      simp only [mulVecLin_apply, eq_comm]
    have h := C.mulVecLin.finrank_range_add_finrank_ker
    rw [← e, Module.finrank_fintype_fun_eq_card, hV] at h
    have : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega
  -- independent rows `a` that span all rows
  obtain ⟨κ, a, inj, spn, ind⟩ := exists_linearIndependent' F (fun i : V => C i)
  haveI : Finite κ := Finite.of_injective a inj
  haveI : Fintype κ := Fintype.ofFinite κ
  haveI : DecidableEq κ := Classical.decEq κ
  have cκ : Fintype.card κ = 2 * k + 1 := by
    rw [← finrank_span_eq_card ind, spn, ← rk, rank_eq_finrank_span_row]
    rfl
  -- the other half of the indices
  let A := Equiv.ofInjective a inj
  have cc : Fintype.card κ = Fintype.card ((Set.range a)ᶜ : Set V) := by
    rw [Fintype.card_compl_set, hV, ← Fintype.card_congr A, cκ]; omega
  let B := Fintype.equivOfCardEq cc
  have split (g : V → F) : ∑ v, g v = ∑ i, g (a i) + ∑ i, g (B i) := by
    rw [← (Equiv.Set.sumCompl (Set.range a)).sum_comp g, Fintype.sum_sum_type, ← A.sum_comp, ← B.sum_comp]
    rfl
  let P : Matrix κ κ F := fun i j => C (a i) (a j)
  let Q : Matrix κ κ F := fun i j => C (a i) (B j)
  have PQ : P * Pᵀ = -(Q * Qᵀ) := by
    ext i j
    rw [neg_apply, mul_apply, mul_apply, eq_neg_iff_add_eq_zero, ← CC (a i) (a j), split]
    rfl
  -- the principal block is nonsingular
  have dP : P.det ≠ 0 := by
    intro h
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 h
    apply x0
    let φ : (V → F) →ₗ[F] F := ∑ i, x i • LinearMap.proj (a i)
    have φa (w : V → F) : φ w = ∑ i, x i * w (a i) := by simp [φ]
    have z (v : V) : φ (C v) = 0 := by
      have m : C v ∈ Submodule.span F (Set.range ((fun i : V => C i) ∘ a)) := by
        rw [spn]; exact Submodule.subset_span ⟨v, rfl⟩
      have l : Submodule.span F (Set.range ((fun i : V => C i) ∘ a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have := congrFun hx j
        simp only [vecMul, dotProduct, Pi.zero_apply] at this
        rw [SetLike.mem_coe, LinearMap.mem_ker, φa, ← this]
        exact sum_congr rfl fun i _ => by rw [Function.comp, sym (a j) (a i)]
      exact l m
    have s0 : ∑ i, x i • ((fun i : V => C i) ∘ a) i = 0 := by
      ext v
      rw [Finset.sum_apply, Pi.zero_apply, ← z v, φa]
      exact sum_congr rfl fun i _ => by simp [sym v (a i)]
    ext i
    exact Fintype.linearIndependent_iff.1 ind x s0 i
  have d := congrArg det PQ
  rw [det_mul, det_transpose, det_neg, det_mul, det_transpose, cκ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at d
  have dQ : Q.det ≠ 0 := by
    intro h; rw [h] at d; simp at d; exact dP d
  refine ⟨P.det / Q.det, ?_⟩
  field_simp
  linear_combination -d

/-- An integral symmetric matrix `C` of order `4k + 2` with `C² = N`: no prime `p ≡ 3 (mod 4)` divides `N` exactly once. -/
theorem no_conference {V : Type} [Fintype V] [DecidableEq V] (C : Matrix V V ℤ) (sym : ∀ i j, C i j = C j i)
    (k : ℕ) (hV : Fintype.card V = 4 * k + 2) (N : ℤ) (sq : ∀ x : V → ℤ, C *ᵥ (C *ᵥ x) = N • x)
    (p : ℕ) (pp : p.Prime) (p3 : p % 4 = 3) (q : ℤ) (hN : N = p * q) (hq : ¬ (p : ℤ) ∣ q) : False := by
  haveI : Fact p.Prime := ⟨pp⟩
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
  let D : Matrix V V (ZMod p) := fun i j => (C i j : ZMod p)
  have cast (z : V → ℤ) : D *ᵥ (fun v => (z v : ZMod p)) = fun v => ((C *ᵥ z) v : ZMod p) := by
    ext v; simp [D, mulVec, dotProduct]
  have lift (x : V → ZMod p) : ∃ z : V → ℤ, x = fun v => (z v : ZMod p) :=
    ⟨fun v => (ZMod.intCast_surjective (x v)).choose, funext fun v => (ZMod.intCast_surjective (x v)).choose_spec.symm⟩
  have q0 : (q : ZMod p) ≠ 0 := fun h => hq ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).1 h)
  refine (ZMod.exists_sq_eq_neg_one_iff.1 (neg_one_square D (fun i j => by simp only [D, sym i j]) k hV fun x => ?_)) p3
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := lift x
    rw [cast] at h
    have dv (v : V) : ∃ y : ℤ, (C *ᵥ z) v = p * y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun h v)
    choose y hy using dv
    have e : C *ᵥ y = q • z := by
      have h1 : C *ᵥ z = (p : ℤ) • y := by ext v; rw [hy v]; rfl
      have h2 := sq z
      rw [h1, mulVec_smul, hN, SemigroupAction.mul_smul] at h2
      exact smul_right_injective _ p0 h2
    refine ⟨(q : ZMod p)⁻¹ • fun v => (y v : ZMod p), ?_⟩
    rw [mulVec_smul, cast, e]
    ext v
    simp [q0]
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := lift y
    rw [cast, cast, sq, hN]
    ext v
    simp

/-! ## Upper bound

Exoo, Harborth and Mengersen (1989) proved `R(K_{2,n}, K_{2,n}) ≤ 4n - 2`, with equality iff a strongly
regular graph with parameters `(4n-3, 2n-2, n-2, n-1)` exists. Here is a self-contained proof of what is
needed: put `k = n - 1`; if `k ≥ 3` and some prime `p ≡ 3 (mod 4)` divides `4k + 1` exactly once, then every
coloring of `4k + 1` points has two points with more than `k` common neighbors of one color. -/
section Upper
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The signed adjacency matrix: `1` red, `-1` blue, `0` on the diagonal. -/
def s (r : V → V → Bool) (i j : V) : ℤ := if i = j then 0 else if r i j then 1 else -1

/-- Red degree minus blue degree. -/
def d (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

/-- No two points have more than `k` common neighbors of one color. -/
def Free (k : ℕ) (r : V → V → Bool) : Prop :=
  ∀ i j, i ≠ j → redCommon r i j ≤ k ∧ blueCommon r i j ≤ k

omit [Fintype V] in
theorem s_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : s r i j = s r j i := by
  unfold s
  by_cases a : i = j
  · simp [a]
  simp [hr i j, a, Ne.symm a]

omit [Fintype V] in
theorem s_sq (r : V → V → Bool) {i j : V} (h : i ≠ j) : s r i j * s r i j = 1 := by
  cases e : r i j <;> simp [s, h, e]

/-- Common neighbors in terms of the signed matrix. -/
theorem commons (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    4 * (redCommon r i j : ℤ) = (Fintype.card V : ℤ) - 2 + d r i + d r j - 2 * s r i j + ∑ k, s r i k * s r j k ∧
    4 * (blueCommon r i j : ℤ) = (Fintype.card V : ℤ) - 2 - d r i - d r j + 2 * s r i j + ∑ k, s r i k * s r j k := by
  constructor
  · have H : 4 * (redCommon r i j : ℤ) = ∑ k, ((1:ℤ) + s r i k + s r j k + s r i k * s r j k
        - (if k = i then 1 + s r i j else 0) - (if k = j then 1 + s r i j else 0)) := by
      unfold redCommon
      rw [card_filter]; push_cast
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      by_cases a : k = i
      · subst k; rw [s_symm hr j i]; simp [s, h]
      by_cases b : k = j
      · subst k; simp [s, h.symm]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, a, b, Ne.symm a, Ne.symm b, u, v]
    rw [H]; simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    simp [d]; ring
  · have H : 4 * (blueCommon r i j : ℤ) = ∑ k, ((1:ℤ) - s r i k - s r j k + s r i k * s r j k
        - (if k = i then 1 - s r i j else 0) - (if k = j then 1 - s r i j else 0)) := by
      unfold blueCommon
      rw [card_filter]; push_cast
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      by_cases a : k = i
      · subst k; rw [s_symm hr j i]; simp [s, h]
      by_cases b : k = j
      · subst k; simp [s, h.symm]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, a, b, Ne.symm a, Ne.symm b, u, v]
    rw [H]; simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    simp [d]; ring

/-- The room left at a pair: four times `k` minus the common neighbors of the color opposite to the pair. -/
def gap (r : V → V → Bool) (i j : V) : ℤ :=
  if i = j then 0 else s r i j * (d r i + d r j) - 1 - ∑ k, s r i k * s r j k

theorem gap_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : gap r i j = gap r j i := by
  unfold gap
  by_cases a : i = j
  · simp [a]
  rw [if_neg a, if_neg (Ne.symm a), s_symm hr i j, add_comm (d r i), sum_congr rfl fun k _ => mul_comm (s r i k) (s r j k)]

theorem gap_red {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    {i j : V} (h : i ≠ j) (c : r i j = true) : gap r i j = 4 * (k - blueCommon r i j) := by
  have b := (commons r hr i j h).2
  have e : s r i j = 1 := by simp [s, h, c]
  rw [hV] at b; push_cast at b
  rw [gap, if_neg h]; rw [e] at b ⊢; linarith

theorem gap_blue {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    {i j : V} (h : i ≠ j) (c : r i j = false) : gap r i j = 4 * (k - redCommon r i j) := by
  have b := (commons r hr i j h).1
  have e : s r i j = -1 := by simp [s, h, c]
  rw [hV] at b; push_cast at b
  rw [gap, if_neg h]; rw [e] at b ⊢; linarith

theorem gap_nonneg {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    (hf : Free k r) (i j : V) : 0 ≤ gap r i j := by
  by_cases h : i = j
  · simp [gap, h]
  have f := hf i j h
  cases c : r i j
  · rw [gap_blue hV hr h c]; have := f.1; omega
  · rw [gap_red hV hr h c]; have := f.2; omega

theorem diag (r : V → V → Bool) (i : V) : ∑ k, s r i k * s r i k = (Fintype.card V : ℤ) - 1 := by
  have sq (k : V) : s r i k * s r i k = (1:ℤ) - (if k = i then 1 else 0) := by
    by_cases a : k = i
    · simp [a, s]
    rw [s_sq r (Ne.symm a), if_neg a, sub_zero]
  simp_rw [sq]; simp

/-- `gap` without the case distinction. -/
theorem gap_eq (r : V → V → Bool) (i j : V) : gap r i j =
    s r i j * (d r i + d r j) - 1 - ∑ k, s r i k * s r j k + (if j = i then (Fintype.card V : ℤ) else 0) := by
  by_cases h : i = j
  · subst j; rw [diag]; simp [gap, s]; ring
  · simp [gap, h, Ne.symm h]

/-- The gaps at a point add up to the square of its imbalance. -/
theorem gap_sum {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i : V) : ∑ j, gap r i j = d r i * d r i := by
  have q : ∑ j, ∑ k, s r i k * s r j k = ∑ k, s r i k * d r k := by
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]; congr 1; exact sum_congr rfl fun j _ => s_symm hr j k
  have a : ∑ j, s r i j * (d r i + d r j) = d r i * d r i + ∑ j, s r i j * d r j := by
    simp_rw [mul_add]; rw [sum_add_distrib, ← Finset.sum_mul]; rfl
  simp_rw [gap_eq]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, q, a]
  simp
  ring

/-- A balanced point sees two points with a positive gap in the same color. -/
theorem same_color {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    (hf : Free k r) {i j z : V} (dz : d r z = 0) (hi : i ≠ z) (g : gap r i j ≠ 0) : s r i z * s r j z = 1 := by
  have g0 (j : V) : gap r j z = 0 := by
    have t := gap_sum hr z
    rw [dz, mul_zero] at t
    rw [gap_symm hr]
    exact (sum_eq_zero_iff_of_nonneg fun j _ => gap_nonneg hV hr hf z j).1 t j (mem_univ j)
  have Q (j : V) : ∑ l, s r j l * s r z l = s r j z * d r j - 1 + (if z = j then (Fintype.card V : ℤ) else 0) := by
    have t := gap_eq r j z
    rw [g0, dz] at t; linarith
  have cube : ∑ j, (∑ l, s r i l * s r j l) * s r j z = ∑ l, s r i l * (s r l z * d r l) - d r i + (Fintype.card V : ℤ) * s r i z := by
    calc _ = ∑ l, s r i l * ∑ j, s r l j * s r z j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
          rw [s_symm hr j l, s_symm hr j z]; ring
      _ = _ := by
          simp_rw [Q, mul_add, mul_sub]
          rw [sum_add_distrib, sum_sub_distrib]
          simp [d]; ring
  have key : ∑ j, gap r i j * s r j z = d r i * d r i * s r i z := by
    have e (j : V) : gap r i j * s r j z = d r i * (s r i j * s r z j) + s r i j * (s r j z * d r j) - s r z j
        - (∑ l, s r i l * s r j l) * s r j z + (if j = i then (Fintype.card V : ℤ) * s r i z else 0) := by
      rw [gap_eq, s_symm hr z j]
      by_cases h : j = i
      · subst j; simp; ring
      · simp [h]; ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, cube, ← Finset.mul_sum, Q, if_neg hi.symm]
    have : ∑ j, s r z j = 0 := dz
    rw [this]; simp; ring
  have bnd (j : V) : 0 ≤ 1 - s r i z * s r j z := by
    unfold s; split_ifs <;> norm_num
  have tot : ∑ j, gap r i j * (1 - s r i z * s r j z) = 0 := by
    have e (j : V) : gap r i j * (1 - s r i z * s r j z) = gap r i j - s r i z * (gap r i j * s r j z) := by ring
    simp_rw [e]
    rw [sum_sub_distrib, ← Finset.mul_sum, key, gap_sum hr]
    have := s_sq r hi
    linear_combination (-(d r i * d r i)) * this
  have t := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (gap_nonneg hV hr hf i j) (bnd j)).1 tot j (mem_univ j)
  rcases mul_eq_zero.1 t with a | a
  · exact absurd a g
  · linarith

/-- Imbalances are even. -/
theorem d_even {k : ℕ} (hV : Fintype.card V = 4 * k + 1) (r : V → V → Bool) (i : V) : ∃ c : ℤ, d r i = 2 * c := by
  refine ⟨∑ j, (if i ≠ j ∧ r i j = true then 1 else 0) - 2 * k, ?_⟩
  have e (j : V) : s r i j = 2 * (if i ≠ j ∧ r i j = true then 1 else 0) - 1 + (if j = i then 1 else 0) := by
    by_cases h : i = j
    · simp [s, h]
    cases c : r i j <;> simp [s, h, Ne.symm h, c]
  unfold d; simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  simp [hV]; ring

/-- Points with more red than blue. -/
def plus (r : V → V → Bool) : Finset V := univ.filter fun i => 0 < d r i

/-- Red neighbors of `i` inside `plus`. -/
def inner (r : V → V → Bool) (i : V) : ℤ := ∑ j ∈ plus r, if i ≠ j ∧ r i j = true then 1 else 0

theorem inner_le {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    (hf : Free k r) {i : V} (hi : 0 < d r i) : 2 * inner r i ≤ d r i := by
  have t : ∑ j ∈ plus r, (if i ≠ j ∧ r i j = true then 2 * d r i else 0) ≤ d r i * d r i := by
    rw [← gap_sum hr i]
    refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => gap_nonneg hV hr hf i j)
    split_ifs with h
    · have dj : 0 < d r j := (mem_filter.1 hj).2
      obtain ⟨c, hc⟩ := d_even hV r j
      have a := (commons r hr i j h.1).1
      have b : (redCommon r i j : ℤ) ≤ k := by exact_mod_cast (hf i j h.1).1
      have e : s r i j = 1 := by simp [s, h.1, h.2]
      rw [hV] at a; push_cast at a
      rw [gap, if_neg h.1]; rw [e] at a ⊢; omega
    · exact gap_nonneg hV hr hf i j
  have u : ∑ j ∈ plus r, (if i ≠ j ∧ r i j = true then 2 * d r i else 0) = d r i * (2 * inner r i) := by
    rw [inner, Finset.mul_sum, Finset.mul_sum]; refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [u] at t
  exact le_of_mul_le_mul_left t hi

/-- Two points of `plus`: how many points outside `plus` are blue to both. -/
theorem outside {k : ℕ} (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool} (hr : ∀ i j, r i j = r j i)
    (hf : Free k r) {i j : V} (hi : i ∈ plus r) (hj : j ∈ plus r) (h : i ≠ j) :
    (∑ z ∈ (plus r)ᶜ, if r i z = false ∧ r j z = false then (1:ℤ) else 0) + (plus r).card ≤ k + 1 := by
  have di := inner_le hV hr hf (mem_filter.1 hi).2
  have dj := inner_le hV hr hf (mem_filter.1 hj).2
  have a := commons r hr i j h
  rw [hV] at a; push_cast at a
  have f := hf i j h
  have f1 : (redCommon r i j : ℤ) ≤ k := by exact_mod_cast f.1
  -- blue common neighbors, inside and outside
  have cnt : (blueCommon r i j : ℤ) = ∑ z ∈ plus r, (if z ≠ i ∧ z ≠ j ∧ r i z = false ∧ r j z = false then (1:ℤ) else 0)
      + ∑ z ∈ (plus r)ᶜ, if r i z = false ∧ r j z = false then (1:ℤ) else 0 := by
    unfold blueCommon
    rw [card_filter]; push_cast
    rw [← sum_add_sum_compl (plus r)]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have zi : z ≠ i := fun e => mem_compl.1 hz (e ▸ hi)
    have zj : z ≠ j := fun e => mem_compl.1 hz (e ▸ hj)
    simp [zi, zj]
  -- inside: every point except `i`, `j` and their red neighbors
  have ins : (plus r).card - 2 - (inner r i - (if r i j = true then 1 else 0)) - (inner r j - (if r i j = true then 1 else 0))
      ≤ ∑ z ∈ plus r, (if z ≠ i ∧ z ≠ j ∧ r i z = false ∧ r j z = false then (1:ℤ) else 0) := by
    have e : ∑ z ∈ plus r, ((1:ℤ) - (if z = i then 1 else 0) - (if z = j then 1 else 0)
        - ((if i ≠ z ∧ r i z = true then 1 else 0) - (if z = j then (if r i j = true then 1 else 0) else 0))
        - ((if j ≠ z ∧ r j z = true then 1 else 0) - (if z = i then (if r i j = true then 1 else 0) else 0)))
        = (plus r).card - 2 - (inner r i - (if r i j = true then 1 else 0)) - (inner r j - (if r i j = true then 1 else 0)) := by
      simp only [sum_sub_distrib, sum_ite_eq', hi, hj, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one, inner]
      ring
    rw [← e]
    refine sum_le_sum fun z _ => ?_
    by_cases zi : z = i
    · subst z; cases c : r i j <;> simp [h, h.symm, hr j i, c]
    by_cases zj : z = j
    · subst z; cases c : r i j <;> simp [h, h.symm, c]
    cases u : r i z <;> cases v : r j z <;> simp [zi, zj, Ne.symm zi, Ne.symm zj, u, v]
  have gp := gap_nonneg hV hr hf i j
  rw [gap, if_neg h] at gp
  cases c : r i j
  · have e : s r i j = -1 := by simp [s, h, c]
    rw [e] at a gp
    simp only [c, Bool.false_eq_true, ↓reduceIte] at ins
    linarith [a.1, a.2]
  · have e : s r i j = 1 := by simp [s, h, c]
    rw [e] at a gp
    simp only [c, ↓reduceIte] at ins
    linarith [a.1, a.2]

/-- At most `k` points have more red than blue. -/
theorem plus_small {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool}
    (hr : ∀ i j, r i j = r j i) (hf : Free k r) : (plus r).card ≤ k := by
  by_contra! big
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (show 1 < (plus r).card by omega)
  have rest : 1 < (((plus r).erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨ab.symm, hb⟩), card_erase_of_mem ha]; omega
  obtain ⟨c, hc, e, he, ce⟩ := one_lt_card.1 rest
  obtain ⟨cb, hc⟩ := mem_erase.1 hc
  obtain ⟨ca, hc⟩ := mem_erase.1 hc
  obtain ⟨eb, he⟩ := mem_erase.1 he
  obtain ⟨ea, he⟩ := mem_erase.1 he
  have nn (i j : V) : 0 ≤ ∑ z ∈ (plus r)ᶜ, if r i z = false ∧ r j z = false then (1:ℤ) else 0 :=
    sum_nonneg fun z _ => by split_ifs <;> norm_num
  have two {i j : V} (hi : i ∈ plus r) (hj : j ∈ plus r) (h : i ≠ j) {z : V} (hz : z ∈ (plus r)ᶜ) :
      ¬ (r i z = false ∧ r j z = false) := by
    have o := outside hV hr hf hi hj h
    have p : ((plus r).card : ℤ) ≥ k + 1 := by exact_mod_cast big
    have t := (sum_eq_zero_iff_of_nonneg (fun z _ => by split_ifs <;> norm_num)).1 (le_antisymm (by linarith) (nn i j)) z hz
    intro q; simp [q] at t
  have small : ((plus r).card : ℤ) ≤ k + 1 := by have := outside hV hr hf ha hb ab; linarith [nn a b]
  have red (i j : V) (hi : i ∈ plus r) (hj : j ∈ plus r) :
      ∑ z ∈ (plus r)ᶜ, (if r i z = true ∧ r j z = true then (1:ℤ) else 0) ≤ redCommon r i j := by
    unfold redCommon
    rw [card_filter]; push_cast
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (plus r)ᶜ) fun z _ _ => by split_ifs <;> norm_num)
    have zi : z ≠ i := fun e => mem_compl.1 hz (e ▸ hi)
    have zj : z ≠ j := fun e => mem_compl.1 hz (e ▸ hj)
    simp [zi, zj]
  have all : ((plus r)ᶜ.card : ℤ) ≤ redCommon r a b + redCommon r c e := by
    refine le_trans ?_ (add_le_add (red a b ha hb) (red c e hc he))
    rw [← sum_add_distrib, card_eq_sum_ones]; push_cast
    refine sum_le_sum fun z hz => ?_
    have t1 := two ha hb ab hz; have t2 := two hc he ce hz
    have t3 := two ha hc ca.symm hz; have t4 := two ha he ea.symm hz
    have t5 := two hb hc cb.symm hz; have t6 := two hb he eb.symm hz
    cases u : r a z <;> cases v : r b z <;> cases w : r c z <;> cases x : r e z <;> simp_all
  have co : ((plus r)ᶜ.card : ℤ) = 4 * k + 1 - (plus r).card := by
    rw [card_compl, hV, Nat.cast_sub (by have := card_le_univ (plus r); omega)]; push_cast; ring
  have f1 : (redCommon r a b : ℤ) ≤ k := by exact_mod_cast (hf a b ab).1
  have f2 : (redCommon r c e : ℤ) ≤ k := by exact_mod_cast (hf c e ce).1
  have hk' : (3:ℤ) ≤ k := by exact_mod_cast hk
  linarith

/-- The coloring with the colors exchanged. -/
def flip (r : V → V → Bool) (i j : V) : Bool := !r i j

theorem d_flip (r : V → V → Bool) (i : V) : d (flip r) i = - d r i := by
  unfold d; rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [s, h]
  cases c : r i j <;> simp [s, flip, h, c]

theorem free_flip {k : ℕ} {r : V → V → Bool} (hf : Free k r) : Free k (flip r) := by
  intro i j h
  have a : redCommon (flip r) i j = blueCommon r i j := by unfold redCommon blueCommon flip; simp
  have b : blueCommon (flip r) i j = redCommon r i j := by unfold redCommon blueCommon flip; simp
  rw [a, b]; exact (hf i j h).symm

/-- **All points are balanced.** -/
theorem balanced {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = 4 * k + 1) {r : V → V → Bool}
    (hr : ∀ i j, r i j = r j i) (hf : Free k r) (i : V) : d r i = 0 := by
  by_contra di
  obtain ⟨j, _, g⟩ : ∃ j ∈ univ, gap r i j ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero
    rw [gap_sum hr]; exact mul_self_ne_zero.2 di
  have ij : i ≠ j := by rintro rfl; simp [gap] at g
  have dj : d r j ≠ 0 := by
    intro h
    have t := gap_sum hr j
    rw [h, mul_zero] at t
    have := (sum_eq_zero_iff_of_nonneg fun l _ => gap_nonneg hV hr hf j l).1 t i (mem_univ i)
    rw [gap_symm hr] at this; exact g this
  -- the balanced points are common neighbors of `i` and `j`
  have bal : (univ.filter fun z => d r z = 0).card ≤ redCommon r i j + blueCommon r i j := by
    unfold redCommon blueCommon
    refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
    have dz : d r z = 0 := (mem_filter.1 hz).2
    have zi : z ≠ i := fun e => di (e ▸ dz)
    have zj : z ≠ j := fun e => dj (e ▸ dz)
    have t := same_color hV hr hf dz zi.symm g
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases u : r i z <;> cases v : r j z <;> simp_all [s, zi.symm, zj.symm]
  have p := plus_small hk hV hr hf
  have m := plus_small hk hV (r := flip r) (fun i j => by simp [flip, hr i j]) (free_flip hf)
  have tot : Fintype.card V ≤ (univ.filter fun z => d r z = 0).card + ((plus r).card + (plus (flip r)).card) := by
    rw [← card_univ]
    refine le_trans (card_le_card fun z _ => ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    simp only [mem_union, plus, mem_filter, mem_univ, true_and, d_flip]
    omega
  have f := hf i j ij
  omega

/-- The signed matrix with a border of ones. -/
def border (r : V → V → Bool) : Matrix (Option V) (Option V) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => s r i j

/-- **Upper bound.** -/
theorem upper (k p q : ℕ) (hk : 3 ≤ k) (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q)
    (hV : Fintype.card V = 4 * k + 1) : Forces (k + 1) (k + 1) V := by
  intro r hr
  by_contra! bad
  have hf : Free k r := fun i j h => ⟨by have := (bad i j h).1; omega, by have := (bad i j h).2; omega⟩
  have zero := balanced hk hV hr hf
  have sq (i j : V) : ∑ l, s r i l * s r j l = (if i = j then (4 * k + 1 : ℤ) else 0) - 1 := by
    have t := gap_sum hr i
    rw [zero i, mul_zero] at t
    have g := (sum_eq_zero_iff_of_nonneg fun l _ => gap_nonneg hV hr hf i l).1 t j (mem_univ j)
    rw [gap_eq, zero i, zero j, hV] at g
    by_cases h : i = j
    · subst j; simp at g ⊢; linarith
    · simp [h, Ne.symm h] at g ⊢; linarith
  have sym (i j : Option V) : border r i j = border r j i := by
    cases i <;> cases j <;> simp [border, s_symm hr]
  have CC : border r * border r = (4 * k + 1 : ℤ) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext i j
    rw [mul_apply, Fintype.sum_option, smul_apply, one_apply]
    have z (i : V) : ∑ l, s r i l = 0 := zero i
    have z' (j : V) : ∑ l, s r l j = 0 := by rw [← zero j]; exact sum_congr rfl fun l _ => s_symm hr l j
    have g (i j : V) : ∑ l, s r i l * s r l j = (if i = j then (4 * k + 1 : ℤ) else 0) - 1 := by
      rw [sum_congr rfl fun l _ => by rw [s_symm hr l j], sq i j]
    cases i with
    | none => cases j with
      | none => simp [border, hV]
      | some j => simp [border, z']
    | some i => cases j with
      | none => simp [border, z]
      | some j =>
        simp only [border, g i j, Option.some.injEq, smul_eq_mul]
        split_ifs <;> ring
  refine no_conference (border r) sym k (by rw [Fintype.card_option, hV]) (4 * k + 1) (fun x => ?_)
    p pp p3 q (by exact_mod_cast hp) (by exact_mod_cast hq)
  rw [mulVec_mulVec, CC, smul_mulVec, one_mulVec]
end Upper
end K2nRamsey
