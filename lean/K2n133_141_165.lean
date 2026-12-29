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

/-! ## Lower bound: two circulant blocks

Vertices are pairs (residue modulo `m`, block). The sets `A` and `B` are given as binary numbers.
The two blocks are complementary, as in the work of Lidický et al., Wesley and Ardila.
Block 1 (`false`): red iff the difference is in `A`. Block 2 (`true`): the nonzero residues outside `A`.
Cross edges: red iff (residue in block 2) - (residue in block 1) is in `B`. -/
section Lower
variable {m : ℕ} [NeZero m]

/-- Membership of a residue in a set written in binary. -/
def bit (A : ℕ) (x : ZMod m) : Bool := Nat.testBit A x.val

def red (A B : ℕ) (p q : ZMod m × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => bit A (q.1 - p.1)
  | false, true  => bit B (q.1 - p.1)
  | true,  false => bit B (p.1 - q.1)
  | true,  true  => decide (q.1 ≠ p.1) && !bit A (q.1 - p.1)

theorem redCommon_equiv {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (σ : V ≃ V)
    (h : ∀ x y, r (σ x) (σ y) = r x y) (x y : V) : redCommon r (σ x) (σ y) = redCommon r x y := by
  unfold redCommon
  refine (card_equiv σ fun z => ?_).symm
  simp [h, σ.injective.eq_iff]

theorem blueCommon_equiv {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (σ : V ≃ V)
    (h : ∀ x y, r (σ x) (σ y) = r x y) (x y : V) : blueCommon r (σ x) (σ y) = blueCommon r x y := by
  unfold blueCommon
  refine (card_equiv σ fun z => ?_).symm
  simp [h, σ.injective.eq_iff]

/-- Translation of both blocks. -/
def shift (k : ZMod m) : (ZMod m × Bool) ≃ (ZMod m × Bool) :=
  (Equiv.addRight k).prodCongr (Equiv.refl Bool)

omit [NeZero m] in
theorem red_shift (A B : ℕ) (k : ZMod m) (p q : ZMod m × Bool) :
    red A B (shift k p) (shift k q) = red A B p q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  cases b <;> cases e <;> simp [red, shift]

omit [NeZero m] in
theorem red_symm (A B : ℕ) (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (p q : ZMod m × Bool) :
    red A B p q = red A B q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : bit A (c - a) = bit A (a - c) := by rw [← neg_sub, hA]
  by_cases hca : c = a
  · subst hca; cases b <;> cases e <;> simp [red]
  · have hac : ¬ a = c := fun h => hca h.symm
    cases b <;> cases e <;> simp [red, h, hca, hac]

/-- The finite check: the pairs at the two base vertices `(0, b)`. -/
abbrev Good (m : ℕ) [NeZero m] (A B n : ℕ) (b : Bool) (q : ZMod m × Bool) : Prop :=
  q ≠ (0, b) → redCommon (red A B) (0, b) q < n ∧ blueCommon (red A B) (0, b) q < n

/-- **Lower bound.** By translation, the check at the base vertices covers every pair. -/
theorem lower (m A B n : ℕ) [NeZero m] (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (base : ∀ b q, Good m A B n b q) : ¬ Forces n n (ZMod m × Bool) := by
  intro h
  obtain ⟨p, q, hpq, hb⟩ := h (red A B) (red_symm A B hA)
  have hp : shift (-p.1) p = (0, p.2) := by
    obtain ⟨a, b⟩ := p; simp [shift]
  have hq : shift (-p.1) q ≠ (0, p.2) := by
    rw [← hp]; exact fun h => hpq ((shift (-p.1)).injective h).symm
  have b := base p.2 (shift (-p.1) q) hq
  rw [← hp, redCommon_equiv _ _ (red_shift A B (-p.1)), blueCommon_equiv _ _ (red_shift A B (-p.1))] at b
  rcases hb with hb | hb
  · exact absurd b.1 (not_lt.2 hb)
  · exact absurd b.2 (not_lt.2 hb)

/-! ### A fast version of the finite check

The same counts done with binary numbers: a neighborhood is a number, a translation is a rotation of its
digits, and the common neighbors of a pair are the ones of a bitwise "and". `good_of_check` proves that this version
implies the original one. -/

/-- How many of the `k` lowest binary digits of `W` are ones. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, W => W % 2 + pop k (W / 2)

theorem pop_eq (k W : ℕ) : pop k W = ∑ z ∈ range k, if Nat.testBit W z = true then 1 else 0 := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ', pop, ih, add_comm]
    congr 1
    · exact sum_congr rfl fun z _ => by rw [Nat.testBit_succ]
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one W with h | h <;> simp [h]

/-- The lowest `m` digits of the result are the cyclic rotation by `x` places of the `m` digits of `W`
    (`rot_bit`). Higher digits may remain and are never read. -/
def rot (m W x : ℕ) : ℕ := (W ||| (W <<< m)) >>> (m - x)

theorem rot_bit {m W x z : ℕ} (hW : W < 2 ^ m) (hx : x < m) (hz : z < m) :
    Nat.testBit (rot m W x) z = Nat.testBit W ((z + (m - x)) % m) := by
  rw [rot, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, add_comm (m - x) z]
  rcases lt_or_ge (z + (m - x)) m with h | h
  · rw [Nat.mod_eq_of_lt h]; simp [not_le.2 h]
  · have e : (z + (m - x)) % m = z + (m - x) - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have w : Nat.testBit W (z + (m - x)) = false :=
      Nat.testBit_lt_two_pow (hW.trans_le (Nat.pow_le_pow_right (by norm_num) h))
    rw [e, w]; simp [h]

/-- The residues `y` such that `(y, f)` is a neighbor of color `c` of `(0, e)` (`true` = red).
    `C` is the set of the opposites of `B`. -/
def nb (m A B C : ℕ) : Bool → Bool → Bool → ℕ
  | true,  false, false => A
  | true,  false, true  => B
  | true,  true,  false => C
  | true,  true,  true  => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, false => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, true  => (2 ^ m - 1) ^^^ B
  | false, true,  false => (2 ^ m - 1) ^^^ C
  | false, true,  true  => A

/-- The eight numbers of `nb` are what they should be. -/
abbrev NbOk (m : ℕ) [NeZero m] (A B C : ℕ) : Prop := ∀ c e f, nb m A B C c e f < 2 ^ m ∧
  ∀ y : ZMod m, Nat.testBit (nb m A B C c e f) y.val = decide ((y, f) ≠ ((0 : ZMod m), e) ∧ red A B (0, e) (y, f) = c)

/-- Common neighbors of color `c` of `(0, b)` and `(x, e)`. -/
def common (m A B C : ℕ) (c b e : Bool) (x : ℕ) : ℕ :=
  pop m (nb m A B C c b false &&& rot m (nb m A B C c e false) x) +
  pop m (nb m A B C c b true &&& rot m (nb m A B C c e true) x)

theorem common_eq (A B C : ℕ) (hN : NbOk m A B C) (c b e : Bool) (x : ZMod m) :
    (univ.filter (fun z : ZMod m × Bool => z ≠ (0, b) ∧ z ≠ (x, e) ∧ red A B (0, b) z = c ∧ red A B (x, e) z = c)).card
      = common m A B C c b e x.val := by
  have key (f : Bool) (z : ZMod m) :
      ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧ red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) ↔
      Nat.testBit (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) z.val = true := by
    have s : (z - x).val = (z.val + (m - x.val)) % m := by
      rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]
    have t := red_shift A B (-x) (x, e) (z, f)
    have e1 : shift (-x) (x, e) = (0, e) := by simp [shift]
    have e2 : shift (-x) (z, f) = (z - x, f) := by simp [shift, sub_eq_add_neg]
    rw [e1, e2] at t
    have u : ((z - x, f) ≠ ((0 : ZMod m), e)) ↔ ((z, f) ≠ (x, e)) := by simp [sub_eq_zero]
    rw [Nat.testBit_and, rot_bit (hN c e f).1 (ZMod.val_lt x) (ZMod.val_lt z), ← s, (hN c b f).2, (hN c e f).2, t]
    simp only [Bool.and_eq_true, decide_eq_true_eq, u]
    tauto
  have r (f : Bool) : (∑ z : ZMod m, if ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧
      red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) then 1 else 0)
      = pop m (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) := by
    rw [pop_eq]
    refine sum_bij' (fun z _ => z.val) (fun z _ => (z : ZMod m)) (fun z _ => mem_range.2 (ZMod.val_lt z))
      (fun _ _ => mem_univ _) (fun z _ => ZMod.natCast_zmod_val z)
      (fun z hz => ZMod.val_cast_of_lt (mem_range.1 hz)) (fun z _ => ?_)
    simp only [key f z]
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, r, r, common, add_comm]

/-- Do all `k < m` satisfy `f`? -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec (f : ℕ → Bool) (m : ℕ) (h : allBelow f m = true) : ∀ k < m, f k = true := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with a | a
    · exact ih h.2 k a
    · rw [a]; exact h.1

/-- The points `(0, b)` and `(x, e)` have fewer than `n` common neighbors of each color. -/
def pairOk (m A B C n : ℕ) (b e : Bool) (x : ℕ) : Bool :=
  (Nat.beq x 0 && e == b) || (Nat.blt (common m A B C true b e x) n && Nat.blt (common m A B C false b e x) n)

def check (m A B C n : ℕ) : Bool :=
  (allBelow (pairOk m A B C n false false) m && allBelow (pairOk m A B C n false true) m) &&
  (allBelow (pairOk m A B C n true false) m && allBelow (pairOk m A B C n true true) m)

theorem good_of_check (A B C n : ℕ) (hN : NbOk m A B C) (h : check m A B C n = true) :
    ∀ b q, Good m A B n b q := by
  intro b ⟨x, e⟩ hq
  have g : pairOk m A B C n b e x.val = true := by
    simp only [check, Bool.and_eq_true] at h
    cases b <;> cases e
    · exact allBelow_spec _ m h.1.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.1.2 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.2 _ (ZMod.val_lt x)
  have nz : (Nat.beq x.val 0 && e == b) = false := by
    rw [Bool.eq_false_iff]
    intro a
    rw [Bool.and_eq_true, beq_iff_eq] at a
    exact hq (Prod.ext ((ZMod.val_eq_zero x).1 (Nat.eq_of_beq_eq_true a.1)) a.2)
  rw [pairOk, nz, Bool.false_or, Bool.and_eq_true] at g
  constructor
  · have := Nat.le_of_ble_eq_true g.1
    rw [← common_eq A B C hN] at this
    exact this
  · have := Nat.le_of_ble_eq_true g.2
    rw [← common_eq A B C hN] at this
    exact this
end Lower

/-- The two bounds together: `4k + 1` is the least number of vertices that forces a red or a blue `K_{2,k+1}`. -/
theorem exact_value (m A B C k p q : ℕ) [NeZero m] (hm : m = 2 * k) (hk : 3 ≤ k) (pp : p.Prime) (p3 : p % 4 = 3)
    (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q) (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (hN : NbOk m A B C)
    (hc : check m A B C (k + 1) = true) :
    Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  refine ⟨upper k p q hk pp p3 hp hq (Fintype.card_fin _), fun M hM => ?_⟩
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact lower m A B (k + 1) hA (good_of_check A B C (k + 1) hN hc) (Forces.mono f hM)

/-- A list of residues as a binary number: bit `x` is set iff `x` is in the list. -/
def ofList (l : List ℕ) : ℕ := l.foldl (fun t x => t ||| (1 <<< x)) 0

/-! ### `R(K_{2,34}, K_{2,34}) = 133` = 7 · 19, modulus 66 -/
namespace N34
def listA : List ℕ := [3, 4, 7, 9, 10, 11, 16, 18, 21, 24, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 40, 42, 45, 48, 50, 55, 56, 57, 59, 62, 63]
def listB : List ℕ := [1, 2, 5, 6, 14, 15, 16, 17, 18, 21, 22, 23, 25, 27, 30, 31, 33, 34, 38, 42, 43, 44, 46, 47, 48, 49, 51, 53, 56, 57, 58, 61, 65]
def A : ℕ := 0x0cb8525f77d250e98
def B : ℕ := 0x2272bdc46cae7c066
/-- the opposites of `B` -/
def C : ℕ := 0x3301f3a9b11dea722
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 33 ∧ listB.length = 33 := by decide +kernel
theorem symm : ∀ x : ZMod 66, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 66 A B C := by decide +kernel
theorem checked : check 66 A B C (33 + 1) = true := by decide +kernel
end N34
theorem ramsey_K2_34_eq_133 : Ramsey 34 34 133 :=
  exact_value 66 N34.A N34.B N34.C 33 7 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N34.symm N34.neighbors N34.checked

/-! ### `R(K_{2,36}, K_{2,36}) = 141` = 3 · 47, modulus 70 -/
namespace N36
def listA : List ℕ := [3, 4, 6, 7, 8, 9, 10, 12, 13, 18, 20, 21, 26, 29, 30, 31, 33, 35, 37, 39, 40, 41, 44, 49, 50, 52, 57, 58, 60, 61, 62, 63, 64, 66, 67]
def listB : List ℕ := [2, 8, 9, 14, 15, 17, 18, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 34, 37, 39, 41, 42, 43, 47, 49, 50, 53, 54, 57, 58, 60, 61, 63, 65, 67]
def A : ℕ := 0x0df61613aae43437d8
def B : ℕ := 0x0ab6668ea5ebe6c304
/-- the opposites of `B` -/
def C : ℕ := 0x1061b3ebd2b8b336a8
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 35 ∧ listB.length = 35 := by decide +kernel
theorem symm : ∀ x : ZMod 70, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 70 A B C := by decide +kernel
theorem checked : check 70 A B C (35 + 1) = true := by decide +kernel
end N36
theorem ramsey_K2_36_eq_141 : Ramsey 36 36 141 :=
  exact_value 70 N36.A N36.B N36.C 35 3 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N36.symm N36.neighbors N36.checked

/-! ### `R(K_{2,42}, K_{2,42}) = 165` = 3 · 55, modulus 82 -/
namespace N42
def listA : List ℕ := [4, 6, 7, 8, 10, 12, 13, 15, 21, 22, 27, 28, 30, 31, 32, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 51, 52, 54, 55, 60, 61, 67, 69, 70, 72, 74, 75, 76, 78]
def listB : List ℕ := [2, 3, 4, 8, 10, 11, 12, 14, 21, 22, 24, 26, 27, 29, 31, 33, 34, 35, 39, 40, 42, 45, 50, 51, 53, 54, 55, 57, 60, 61, 64, 65, 67, 68, 71, 72, 76, 77, 79, 80, 81]
def A : ℕ := 0x05d6830dd3fe5d860b5d0
def B : ℕ := 0x3b19b32ec258ead605d1c
/-- the opposites of `B` -/
def C : ℕ := 0x1c5d035ab8d21ba66cc6e
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 41 ∧ listB.length = 41 := by decide +kernel
theorem symm : ∀ x : ZMod 82, bit A (-x) = bit A x := by decide +kernel
theorem neighbors : NbOk 82 A B C := by decide +kernel
theorem checked : check 82 A B C (41 + 1) = true := by decide +kernel
end N42
theorem ramsey_K2_42_eq_165 : Ramsey 42 42 165 :=
  exact_value 82 N42.A N42.B N42.C 41 3 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) N42.symm N42.neighbors N42.checked


end K2nRamsey

#print axioms K2nRamsey.upper
#print axioms K2nRamsey.exact_value
#print axioms K2nRamsey.N34.lists
#print axioms K2nRamsey.ramsey_K2_34_eq_133
#print axioms K2nRamsey.N36.lists
#print axioms K2nRamsey.ramsey_K2_36_eq_141
#print axioms K2nRamsey.N42.lists
#print axioms K2nRamsey.ramsey_K2_42_eq_165
