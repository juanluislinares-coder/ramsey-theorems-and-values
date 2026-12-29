import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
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
open Finset BigOperators

/-! # A general theorem on book Ramsey numbers, and 65 values

A red/blue coloring of the complete graph on `V` is a symmetric function `r : V → V → Bool`
(`true` = red); its diagonal is never used. The book `B_k` is `k` triangles sharing one edge.
A red `B_k` exists iff some red edge has at least `k` common red neighbors, and likewise for blue.

Main statements, for two books with `a ≤ b` pages and `m = a + b`:
* `rule`: the two-circle coloring given by `A = -A` and `|B| = a` avoids a red `B_a` and a blue `B_b` iff the cyclic
  autocorrelations of two words satisfy `C_P(j) + C_Q(j) ≤ 0` for every `j ≠ 0`.
* `parabola`: then `(b-a)² + 3r² ≤ 2(a+b) - 1`, where `r = 2|A| - m + 1`.
* `general`: then `R(B_a, B_b)` is `2(a+b) + 1` or `2(a+b) + 2`.
* `general_exact`: and it is `2(a+b) + 1` for `b - a ≤ 4`, under the arithmetic conditions in `Closed`.
The 65 values at the end are instances of `general_exact`. Both values of `general` occur: `R(B_1, B_1) = 6`,
`R(B_2, B_5) = 16` and `R(B_4, B_6) = 22` are of the second kind.

Upper bounds: Rousseau and Sheehan (1978) for the general one and differences 0 and 1; Dai and Lin for 2; Ardila (2026) for 3 and 4. -/
namespace BookTheorem

/-- Common neighbors of color `c` of `x` and `y`. -/
def pagesOf {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = c ∧ r y z = c)).card

/-- Common red neighbors of `x` and `y`: the pages of the red book on the edge `xy`. -/
abbrev redPages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf true r x y

/-- Common blue neighbors of `x` and `y`. -/
abbrev bluePages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf false r x y

/-- Every coloring of the complete graph on `V` has a red `B_a` or a blue `B_b`. -/
def Forces (a b : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ r : V → V → Bool, (∀ x y, r x y = r y x) →
    ∃ x y, x ≠ y ∧ ((r x y = true ∧ a ≤ redPages r x y) ∨ (r x y = false ∧ b ≤ bluePages r x y))

/-- `R(B_a, B_b) = N`: `N` is the least number of vertices that forces one of the two books. -/
def BookRamsey (a b N : ℕ) : Prop := IsLeast {M : ℕ | Forces a b (Fin M)} N

/-! ## Monotonicity -/

/-- If a set of vertices forces a book, so does every set that contains a copy of it. -/
theorem Forces.mono {a b : ℕ} {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (h : Forces a b V) : Forces a b W := by
  intro r hr
  obtain ⟨x, y, hxy, hb⟩ := h (fun u v => r (f u) (f v)) (fun u v => hr _ _)
  have key (c : Bool) : pagesOf c (fun u v => r (f u) (f v)) x y ≤ pagesOf c r (f x) (f y) := by
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨f.injective.ne hz.1, f.injective.ne hz.2.1, hz.2.2⟩
  refine ⟨f x, f y, f.injective.ne hxy, ?_⟩
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact Or.inl ⟨e, hb.trans (key true)⟩
  · exact Or.inr ⟨e, hb.trans (key false)⟩

/-! ## Upper bounds

The two bounds are due to Ardila (2026): `R(B_{n-3}, B_n) ≤ 4n - 5` if `n - 1` is not a square, and
`R(B_{n-4}, B_n) ≤ 4n - 7` for even `n ≠ 70`. The proofs below are written with the signed matrix `S`.
1. (`total`) The slacks of all the edges add up to `-∑ (3 d² + 2 k d)`, where `d` is red minus blue degree.
2. (in `upper3` and `upper4`) Hence every slack is zero and the coloring is regular; for `k = 4` this uses that the
   neighborhoods of a vertex have an even number of incidences (`even_pages`).
3. (`trace_sq`, `border`) A bordered matrix `H` satisfies `H² = c·I`, so its trace is a multiple of `√c`. -/
section Upper
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The signed adjacency matrix: `1` red, `-1` blue, `0` on the diagonal. -/
def s (r : V → V → Bool) (i j : V) : ℤ := if i = j then 0 else if r i j then 1 else -1

/-- Red degree minus blue degree. -/
def d (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

/-- The inner product of two rows of the signed matrix. -/
def G (r : V → V → Bool) (i j : V) : ℤ := ∑ k, s r i k * s r j k

omit [Fintype V] in
theorem s_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : s r i j = s r j i := by
  unfold s
  by_cases a : i = j
  · simp [a]
  simp [hr i j, a, Ne.symm a]

/-- The pages of an edge in terms of the signed matrix. -/
theorem pages (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
    (Fintype.card V : ℤ) - 4 + s r i j * (d r i + d r j) + G r i j := by
  have H : 4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
      ∑ k, ((1:ℤ) - (if k = i then 2 else 0) - (if k = j then 2 else 0)
       + s r i j * (s r i k + s r j k) + s r i k * s r j k) := by
    unfold redPages bluePages pagesOf
    rw [card_filter, card_filter]
    push_cast
    cases e : r i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _
    all_goals
      by_cases a : k = i
      · subst k
        simp [s, h, h.symm, hr j i, e]
      by_cases b : k = j
      · subst k
        simp [s, h, h.symm, e]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, h, a, b, Ne.symm a, Ne.symm b, e, u, v]
  rw [H, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← Finset.mul_sum, sum_add_distrib]
  simp [d, G]
  ring

/-- Four times the slack of the edge `ij` (zero on the diagonal), for the difference `k`. -/
def slack (k : ℤ) (r : V → V → Bool) (i j : V) : ℤ :=
  (if i = j then (Fintype.card V : ℤ) else 0) - (G r i j + s r i j * d r i + s r j i * d r j + 2 * k * s r i j + 1)

theorem slack_diag (k : ℤ) (r : V → V → Bool) (i : V) : slack k r i i = 0 := by
  have sq (j : V) : s r i j * s r i j = (1:ℤ) - (if j = i then 1 else 0) := by
    by_cases a : j = i
    · simp [a, s]
    cases b : r i j <;> simp [s, b, Ne.symm a, a]
  unfold slack G
  simp_rw [sq]
  rw [sum_sub_distrib]
  simp [s]

/-- The slack of an edge is four times the number of missing pages. -/
theorem slack_edge (k n : ℤ) (hN : (Fintype.card V : ℤ) = 4 * n - 2 * k + 1) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    slack k r i j = 4 * (if r i j then n - k - 1 - (redPages r i j : ℤ) else n - 1 - (bluePages r i j : ℤ)) := by
  have a := pages r hr i j h
  rw [hN] at a
  unfold slack
  rw [if_neg h, s_symm hr j i]
  cases e : r i j
  · have t : s r i j = -1 := by simp [s, h, e]
    simp only [e, Bool.false_eq_true, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith
  · have t : s r i j = 1 := by simp [s, h, e]
    simp only [e, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith

/-- Double counting: the slacks add up to `-∑ (3 d² + 2 k d)`. -/
theorem total (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    ∑ i, ((∑ j, slack k r i j) + (3 * (d r i * d r i) + 2 * k * d r i)) = 0 := by
  have col (i : V) : ∑ j, s r j i = d r i := sum_congr rfl (fun j _ => s_symm hr j i)
  have gram : (∑ i, ∑ j, G r i j) = ∑ k, d r k * d r k := by
    calc
      _ = ∑ i, ∑ k, s r i k * d r k := by
        apply sum_congr rfl
        intro i _
        unfold G
        rw [sum_comm]
        simp_rw [← Finset.mul_sum, col]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← Finset.sum_mul, col]
  have left : (∑ i, ∑ j, s r i j * d r i) = ∑ i, d r i * d r i := by
    simp_rw [← Finset.sum_mul]
    rfl
  have right : (∑ i, ∑ j, s r j i * d r j) = ∑ i, d r i * d r i := by
    rw [sum_comm]
    exact left
  have tot : (∑ i, ∑ j, s r i j) = ∑ i, d r i := rfl
  unfold slack
  simp only [sum_sub_distrib, sum_add_distrib, gram, left, right, ← Finset.mul_sum, tot, sum_ite_eq,
    mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The degree in color `c`. -/
def deg (c : Bool) (r : V → V → Bool) (i : V) : ℕ := (univ.filter (fun j => i ≠ j ∧ r i j = c)).card

theorem deg_add (r : V → V → Bool) (i : V) : (deg true r i : ℤ) + deg false r i = Fintype.card V - 1 := by
  unfold deg
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_add_distrib]
  have e (j : V) : ((if i ≠ j ∧ r i j = true then (1:ℤ) else 0) + if i ≠ j ∧ r i j = false then 1 else 0)
      = 1 - if i = j then 1 else 0 := by
    by_cases a : i = j
    · simp [a]
    cases b : r i j <;> simp [a]
  rw [sum_congr rfl (fun j _ => e j), sum_sub_distrib]
  simp

theorem deg_sub (r : V → V → Bool) (i : V) : d r i = (deg true r i : ℤ) - deg false r i := by
  unfold deg d
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : i = j
  · simp [s, a]
  cases b : r i j <;> simp [s, a, b]

/-- With an odd number of vertices, red minus blue degree is even. -/
theorem d_even (r : V → V → Bool) (i : V) (m : ℤ) (hN : (Fintype.card V : ℤ) = 2 * m + 1) : ∃ t : ℤ, d r i = 2 * t := by
  refine ⟨deg true r i - m, ?_⟩
  have a := deg_add r i
  have b := deg_sub r i
  omega

omit [DecidableEq V] in
/-- A symmetric function that vanishes on the diagonal has an even sum. -/
theorem even_sum (f : V → V → ℕ) (sy : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) : Even (∑ i, ∑ j, f i j) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  rw [← Fintype.sum_prod_type' (fun i j => (f i j : ZMod 2))]
  refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [sy p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · intro p _ h e
    have : p.2 = p.1 := congrArg Prod.fst e
    apply h
    rw [this, z]
    rfl
  · intro p _; exact mem_univ _
  · intro p _; rfl

/-- The pages of color `c` on the edges of color `c` at a vertex add up to an even number. -/
theorem even_pages (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) :
    Even (∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0) := by
  have e := even_sum (fun j z => if (i ≠ j ∧ r i j = c) ∧ (i ≠ z ∧ r i z = c) ∧ j ≠ z ∧ r j z = c then 1 else 0)
    (fun j z => by
      refine if_congr ?_ rfl rfl
      rw [hr j z]
      constructor <;> rintro ⟨a, b, h1, h2⟩ <;> exact ⟨b, a, h1.symm, h2⟩)
    (fun j => by simp)
  convert e using 2 with j
  split_ifs with h
  · unfold pagesOf
    rw [card_filter]
    refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨a, b, h1, h2⟩; exact ⟨h, ⟨a.symm, h1⟩, b.symm, h2⟩
    · rintro ⟨_, ⟨a, h1⟩, b, h2⟩; exact ⟨a.symm, b.symm, h1, h2⟩
  · symm
    exact sum_eq_zero fun z _ => if_neg fun a => h a.1

/-- If the degree and the largest allowed number of pages are odd, some page is missing at the vertex. -/
theorem missing (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) (q : ℤ) (hq : Odd q)
    (hd : Odd (deg c r i)) (le : ∀ j, i ≠ j → r i j = c → (pagesOf c r i j : ℤ) ≤ q) :
    1 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
  have e : (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0)
      = deg c r i * q - ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
    unfold deg
    rw [card_filter]
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have od : Odd (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0) := by
    rw [e]
    have a : Odd ((deg c r i : ℤ) * q) := (by exact_mod_cast hd : Odd (deg c r i : ℤ)).mul hq
    have b : Even ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
      exact_mod_cast even_pages c r hr i
    exact a.sub_even b
  have nn : 0 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
    refine sum_nonneg fun j _ => ?_
    split_ifs with h
    · linarith [le j h.1 h.2]
    · exact le_rfl
  rcases od with ⟨t, ht⟩
  omega

/-- An integral matrix `H` with `H² = c·I`: the square of its trace is `c` times the square of an integer
    with the parity of the order. -/
theorem trace_sq {W : Type} [Fintype W] [DecidableEq W] (H : Matrix W W ℤ) (c : ℤ) (hc : 0 < c)
    (sq : H * H = c • (1 : Matrix W W ℤ)) : ∃ q : ℤ, H.trace ^ 2 = (2 * q - Fintype.card W) ^ 2 * c := by
  let w : ℝ := Real.sqrt c
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have w0 : w ≠ 0 := (Real.sqrt_pos.2 cr).ne'
  have ww : w * w = c := Real.mul_self_sqrt cr.le
  let R : Matrix W W ℝ := H.map (Int.castRingHom ℝ)
  have RR : R * R = (c : ℝ) • (1 : Matrix W W ℝ) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun sq i) j)
    rw [Matrix.mul_apply] at h ⊢
    push_cast at h
    simp only [R, Matrix.map_apply, Int.coe_castRingHom]
    rw [h]
    by_cases ij : i = j <;> simp [ij]
  let P : Matrix W W ℝ := (1/2 : ℝ) • ((1 : Matrix W W ℝ) + w⁻¹ • R)
  have PP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, RR]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← ww]
    field_simp
    ring
  have idem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, PP]
  have pr := (LinearMap.isProj_range_iff_isIdempotentElem _).2 idem
  have tr := pr.trace
  rw [Matrix.trace_toLin'_eq] at tr
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  set q := Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) with hq
  have t1 : P.trace = (1/2) * (Fintype.card W + w⁻¹ * R.trace) := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  have t2 : R.trace = (H.trace : ℝ) := by
    simp [R, Matrix.trace, Matrix.diag]
  rw [t1, t2] at tr
  have t3 : (H.trace : ℝ) = (2 * q - Fintype.card W) * w := by
    field_simp at tr
    linarith
  have : ((H.trace ^ 2 : ℤ) : ℝ) = (((2 * (q:ℤ) - Fintype.card W) ^ 2 * c : ℤ) : ℝ) := by
    push_cast
    rw [t3, ← ww]
    ring
  exact_mod_cast this

/-- Bordering a regular rigid coloring: `S + w·I` with a row and a column of ones and the corner `-(e + w)`. -/
theorem border (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (e w N : ℤ) (hN : (Fintype.card V : ℤ) = N)
    (reg : ∀ i, d r i = e) (rows : ∀ i j, G r i j = (if i = j then N else 0) - 1 - 2 * w * s r i j)
    (hc : (e + w) ^ 2 = w ^ 2) (c0 : 0 < N + w ^ 2) :
    ∃ q : ℤ, (N * w - (e + w)) ^ 2 = (2 * q - (N + 1)) ^ 2 * (N + w ^ 2) := by
  let H : Matrix (Option V) (Option V) ℤ := fun a b => match a, b with
    | none, none => -(e + w)
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => s r i j + if i = j then w else 0
  have row (i : V) : ∑ j, s r i j = e := reg i
  have HH : H * H = (N + w ^ 2) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [H, mul_one, sum_const, card_univ, nsmul_eq_mul, hN, ↓reduceIte, smul_eq_mul]
      linarith
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [sum_congr rfl (fun k _ => s_symm hr k j), row j]
      ring
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [row i]
      ring
    · have t (k : V) : (s r i k + if i = k then w else 0) * (s r k j + if k = j then w else 0)
          = s r i k * s r j k + (if i = k then w * s r k j else 0) + (if k = j then w * s r i k else 0)
            + (if i = k then (if k = j then w * w else 0) else 0) := by
        rw [s_symm hr j k]
        split_ifs <;> ring
      simp only [H, one_mul]
      rw [sum_congr rfl (fun k _ => t k)]
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, Option.some.injEq, smul_eq_mul]
      rw [show (∑ k, s r i k * s r j k) = G r i j from rfl, rows i j]
      split_ifs <;> ring
  obtain ⟨q, hq⟩ := trace_sq H (N + w ^ 2) c0 HH
  refine ⟨q, ?_⟩
  have tr : H.trace = N * w - (e + w) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, H, s, ↓reduceIte, zero_add, sum_const, card_univ,
      nsmul_eq_mul, hN]
    ring
  rw [tr, Fintype.card_option] at hq
  push_cast at hq
  rw [hN] at hq
  exact hq

/-- If all the slacks vanish, the rows of the signed matrix are determined by the degrees. -/
theorem rows_of_slack (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (z : ∀ i j, slack k r i j = 0) (i j : V) :
    G r i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - 2 * k * s r i j - s r i j * (d r i + d r j) := by
  have h := z i j
  unfold slack at h
  rw [s_symm hr j i] at h
  linarith

/-- **Upper bound, difference 3** (Ardila). -/
theorem upper3 (n : ℕ) (hV : Fintype.card V + 5 = 4 * n) (sqf : ¬ IsSquare (n - 1)) : Forces (n - 3) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 3 + 1 := by omega
  have n2 : 2 ≤ n := by omega
  have nn (i j : V) : 0 ≤ slack 3 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 3 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 3) (by rw [hN]; ring)
  have dd (i : V) : 0 ≤ 3 * (d r i * d r i) + 2 * 3 * d r i := by
    obtain ⟨t, ht⟩ := ev i
    rw [ht]
    rcases le_or_gt 0 t with a | a
    · positivity
    · have : t ≤ -1 := by omega
      nlinarith
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sum_nonneg fun j _ => nn i j) (dd i))).1 (total 3 r hr)
  have z (i j : V) : slack 3 r i j = 0 := by
    have a := S i (mem_univ i)
    have b : ∑ j, slack 3 r i j = 0 := by linarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 b j (mem_univ j)
  have two (i : V) : d r i = 0 ∨ d r i = -2 := by
    have a := S i (mem_univ i)
    have b : d r i * (d r i + 2) = 0 := by nlinarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    rcases mul_eq_zero.1 b with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have rows := rows_of_slack 3 r hr z
  -- the coloring is regular: `S` commutes with `S²`
  have reg (i j : V) : d r i = d r j := by
    by_contra ne
    have ij : i ≠ j := fun h => ne (by rw [h])
    have c1 : ∑ k, G r i k * s r k j = ∑ k, s r i k * G r k j := by
      simp only [G, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      rw [s_symm hr k l, s_symm hr k j]
      ring
    have e1 : ∑ k, G r i k * s r k j = (Fintype.card V : ℤ) * s r i j - d r j - 6 * G r i j - d r i * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : G r i k * s r k j = (if i = k then (Fintype.card V : ℤ) * s r k j else 0) - s r j k
          - 6 * (s r i k * s r j k) - d r i * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows i k, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
    have e2 : ∑ k, s r i k * G r k j = (Fintype.card V : ℤ) * s r i j - d r i - 6 * G r i j - d r j * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : s r i k * G r k j = (if k = j then (Fintype.card V : ℤ) * s r i k else 0) - s r i k
          - 6 * (s r i k * s r j k) - d r j * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows k j, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
      rfl
    have e3 : (d r i - d r j) * (G r i j - 1) = 0 := by linarith
    have g1 : G r i j = 1 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd (by linarith) ne
      · linarith
    have g2 := rows i j
    rw [if_neg ij, g1] at g2
    have sg : s r i j = 1 ∨ s r i j = -1 := by cases e : r i j <;> simp [s, ij, e]
    rcases two i with a | a <;> rcases two j with b | b <;> rcases sg with c | c <;> rw [a, b, c] at g2 <;> omega
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases two v with h | h
  · -- all degrees balanced: a parity contradiction
    have rg (i : V) : d r i = 0 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr 0 3 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have : (6 * (n:ℤ) - 9) ^ 2 = 4 * ((q - 2 * n + 2) ^ 2 * (n + 1)) := by linarith
    have o : Odd ((6 * (n:ℤ) - 9) ^ 2) := Odd.pow ⟨3 * n - 5, by ring⟩
    rw [this] at o
    obtain ⟨t, ht⟩ := o
    omega
  · -- the bordered matrix is a symmetric Hadamard matrix with constant diagonal
    have rg (i : V) : d r i = -2 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr (-2) 1 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have m0 : (n:ℤ) - 1 ≠ 0 := by omega
    have : ((n:ℤ) - 1) * ((n - 1) - (q - 2 * n + 2) ^ 2) = 0 := by linarith
    have k2 : (n:ℤ) - 1 = (q - 2 * n + 2) ^ 2 := by
      rcases mul_eq_zero.1 this with a | a
      · exact absurd a m0
      · linarith
    apply sqf
    refine ⟨(q - 2 * n + 2).natAbs, ?_⟩
    zify
    rw [Nat.cast_sub (by omega), abs_mul_abs_self]
    push_cast
    rw [k2]; ring

/-- **Upper bound, difference 4** (Ardila). -/
theorem upper4 (n : ℕ) (hV : Fintype.card V + 7 = 4 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70) :
    Forces (n - 4) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 4 + 1 := by omega
  have nn (i j : V) : 0 ≤ slack 4 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 4 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 4) (by rw [hN]; ring)
  -- a vertex with `d = -2` misses a red page and a blue page
  have eight (i : V) (h : d r i = -2) : 8 ≤ ∑ j, slack 4 r i j := by
    have a := deg_add r i
    have b := deg_sub r i
    rw [h] at b
    rw [hN] at a
    obtain ⟨t, ht⟩ := en
    have R := missing true r hr i (n - 4 - 1) ⟨t - 3, by omega⟩ ⟨n - 3, by omega⟩
      (fun j ij e => by have : pagesOf true r i j < n - 4 := (bad i j ij).1 e; omega)
    have B := missing false r hr i (n - 1) ⟨t - 1, by omega⟩ ⟨n - 2, by omega⟩
      (fun j ij e => by have : pagesOf false r i j < n := (bad i j ij).2 e; omega)
    have e (j : V) : slack 4 r i j = 4 * ((if i ≠ j ∧ r i j = true then (n:ℤ) - 4 - 1 - (pagesOf true r i j : ℤ) else 0)
        + if i ≠ j ∧ r i j = false then (n:ℤ) - 1 - (pagesOf false r i j : ℤ) else 0) := by
      by_cases ij : i = j
      · subst j; rw [slack_diag]; simp
      rw [slack_edge 4 n hN r hr i j ij]
      cases c : r i j <;> simp [ij]
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, sum_add_distrib]
    linarith
  have g (i : V) : 0 ≤ (∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) ∧
      ((∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) = 0 → d r i = 0) := by
    have row := sum_nonneg (s := univ) fun j _ => nn i j
    obtain ⟨t, ht⟩ := ev i
    by_cases t1 : t = -1
    · have h : d r i = -2 := by rw [ht, t1]; norm_num
      have := eight i h
      rw [h]
      constructor
      · linarith
      · intro; linarith
    · rw [ht]
      have p : 0 ≤ t * (3 * t + 4) := by
        rcases le_or_gt 0 t with a | a
        · positivity
        · have : t ≤ -2 := by omega
          nlinarith
      refine ⟨by nlinarith, fun h => ?_⟩
      have : t * (3 * t + 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with a | a
      · rw [a]; norm_num
      · omega
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => (g i).1)).1 (total 4 r hr)
  have rg (i : V) : d r i = 0 := (g i).2 (S i (mem_univ i))
  have z (i j : V) : slack 4 r i j = 0 := by
    have a := S i (mem_univ i)
    rw [rg i] at a
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (by linarith) j (mem_univ j)
  have rows := rows_of_slack 4 r hr z
  obtain ⟨q, hq⟩ := border r hr 0 4 (4 * n - 2 * 4 + 1) hN rg
    (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
  -- `4n + 9` divides `4 · 289`, so it is 289
  have k1 : 64 * ((n:ℤ) - 2) ^ 2 = (q - 2 * n + 3) ^ 2 * (4 * n + 9) := by linarith
  have k2 : (4 * (n:ℤ) + 9) ∣ 4 * 289 :=
    ⟨(q - 2 * n + 3) ^ 2 - 4 * (4 * n - 25), by linear_combination k1⟩
  have k3 : (4 * n + 9) ∣ 4 * 289 := by exact_mod_cast k2
  have k4 : (4 * n + 9) ∣ 289 := by
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ k3
    rw [show 4 * n + 9 = 1 + 4 * (n + 2) by ring]
    simp
  have k5 : 4 * n + 9 ∈ Nat.divisors (17 ^ 2) := Nat.mem_divisors.2 ⟨by simpa using k4, by norm_num⟩
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 17)] at k5
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at k5
  obtain ⟨x, hx, k6⟩ := k5
  interval_cases x <;> omega
end Upper

/-! ## Lower bound: two circulant blocks

Vertices are pairs (residue modulo `m`, block). The sets `A` and `B` are given as binary numbers.
The two blocks are complementary, as in the work of Ardila.
Block 1 (`false`): red iff the difference is in `A`. Block 2 (`true`): the complement of `A`.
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

theorem pagesOf_equiv {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (σ : V ≃ V)
    (h : ∀ x y, r (σ x) (σ y) = r x y) (x y : V) : pagesOf c r (σ x) (σ y) = pagesOf c r x y := by
  unfold pagesOf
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

/-- The finite check: the edges at the two base vertices `(0, b)`. -/
abbrev Good (m : ℕ) [NeZero m] (A B a n : ℕ) (b : Bool) (q : ZMod m × Bool) : Prop :=
  q ≠ (0, b) → (red A B (0, b) q = true → redPages (red A B) (0, b) q < a) ∧
    (red A B (0, b) q = false → bluePages (red A B) (0, b) q < n)

/-- **Lower bound.** By translation, the check at the base vertices covers every edge. -/
theorem lower (m A B a n : ℕ) [NeZero m] (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (base : ∀ b q, Good m A B a n b q) : ¬ Forces a n (ZMod m × Bool) := by
  intro h
  obtain ⟨p, q, hpq, hb⟩ := h (red A B) (red_symm A B hA)
  have hp : shift (-p.1) p = (0, p.2) := by
    obtain ⟨a, b⟩ := p; simp [shift]
  have hq : shift (-p.1) q ≠ (0, p.2) := by
    rw [← hp]; exact fun h => hpq ((shift (-p.1)).injective h).symm
  have b := base p.2 (shift (-p.1) q) hq
  rw [← hp, redPages, bluePages, pagesOf_equiv _ _ _ (red_shift A B (-p.1)),
    pagesOf_equiv _ _ _ (red_shift A B (-p.1)), red_shift] at b
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact absurd (b.1 e) (not_lt.2 hb)
  · exact absurd (b.2 e) (not_lt.2 hb)
/-! ### A fast version of the finite check

The same counts done with binary numbers: a neighborhood is a number, a translation is a rotation of its
digits, and the pages of an edge are the ones of a bitwise "and". `good_of_check` proves that this version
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

/-- The edge from `(0, b)` to `(x, e)` is not the spine of a forbidden book. -/
def edgeOk (m A B C a n : ℕ) (b e : Bool) (x : ℕ) : Bool :=
  (Nat.beq x 0 && e == b) || bif Nat.testBit (nb m A B C true b e) x then Nat.blt (common m A B C true b e x) a
    else Nat.blt (common m A B C false b e x) n

def check (m A B C a n : ℕ) : Bool :=
  (allBelow (edgeOk m A B C a n false false) m && allBelow (edgeOk m A B C a n false true) m) &&
  (allBelow (edgeOk m A B C a n true false) m && allBelow (edgeOk m A B C a n true true) m)

theorem good_of_check (A B C a₀ n : ℕ) (hN : NbOk m A B C) (h : check m A B C a₀ n = true) :
    ∀ b q, Good m A B a₀ n b q := by
  intro b ⟨x, e⟩ hq
  have g : edgeOk m A B C a₀ n b e x.val = true := by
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
  have a : Nat.testBit (nb m A B C true b e) x.val = red A B (0, b) (x, e) := by
    rw [(hN true b e).2 x]
    cases r : red A B (0, b) (x, e) <;> simp [hq]
  rw [edgeOk, nz, Bool.false_or, a] at g
  constructor
  · intro r
    rw [r, cond_true] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
  · intro r
    rw [r, cond_false] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
end Lower

/-- The two-block coloring rules out every smaller number of vertices. -/
theorem least (m A B C a n N : ℕ) [NeZero m] (hN : N = 2 * m + 1) (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (nb : NbOk m A B C) (hc : check m A B C a n = true) (M : ℕ) (hM : Forces a n (Fin M)) : N ≤ M := by
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact lower m A B a n hA (good_of_check A B C a n nb hc) (Forces.mono f hM)

/-- Difference 3: `4n - 5` is the least number of vertices that forces one of the books. -/
theorem exact3 (m A B C n : ℕ) [NeZero m] (hm : m + 3 = 2 * n) (sqf : ¬ IsSquare (n - 1))
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 3) n = true) :
    BookRamsey (n - 3) n (4 * n - 5) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper3 n (by rw [Fintype.card_fin]; omega) sqf, least m A B C (n - 3) n _ (by omega) hA nb hc⟩

/-- Difference 4: `4n - 7` is the least number of vertices that forces one of the books. -/
theorem exact4 (m A B C n : ℕ) [NeZero m] (hm : m + 4 = 2 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70)
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 4) n = true) :
    BookRamsey (n - 4) n (4 * n - 7) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper4 n (by rw [Fintype.card_fin]; omega) n5 en n70, least m A B C (n - 4) n _ (by omega) hA nb hc⟩

/-- A list of residues as a binary number: bit `x` is set iff `x` is in the list. -/
def ofList (l : List ℕ) : ℕ := l.foldl (fun t x => t ||| (1 <<< x)) 0


/-! ## The general upper bound (Rousseau and Sheehan, 1978) -/
section General
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `2(a+b)+2` vertices force one of the books as soon as `(b-a)² < 3(2(a+b)+1)`. -/
theorem upper_general (a b : ℕ) (hV : Fintype.card V = 2 * (a + b) + 2)
    (h : ((b:ℤ) - a) ^ 2 < 3 * (2 * (a + b) + 1)) : Forces a b V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 2 * (a + b) + 2 := by exact_mod_cast hV
  set k : ℤ := (b:ℤ) - a with hk
  have one (i j : V) : (if i = j then (0:ℤ) else 1) ≤ slack k r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]; simp
    have p := pages r hr i j ij
    have q := bad i j ij
    rw [if_neg ij]
    unfold slack
    rw [if_neg ij, s_symm hr j i]
    rw [hN] at p
    cases e : r i j
    · have t : s r i j = -1 := by simp [s, ij, e]
      have w : (bluePages r i j : ℤ) + 1 ≤ b := by exact_mod_cast q.2 e
      simp only [e, Bool.false_eq_true, ↓reduceIte] at p
      rw [t] at p ⊢
      linarith
    · have t : s r i j = 1 := by simp [s, ij, e]
      have w : (redPages r i j : ℤ) + 1 ≤ a := by exact_mod_cast q.1 e
      simp only [e, ↓reduceIte] at p
      rw [t] at p ⊢
      linarith
  have row (i : V) : (Fintype.card V : ℤ) - 1 ≤ ∑ j, slack k r i j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => one i j)
    have e (j : V) : (if i = j then (0:ℤ) else 1) = 1 - if i = j then 1 else 0 := by split_ifs <;> simp
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib]
    simp
  have pos (i : V) : 0 < (∑ j, slack k r i j) + (3 * (d r i * d r i) + 2 * k * d r i) := by
    have := row i
    rw [hN] at this
    nlinarith [sq_nonneg (3 * d r i + k)]
  have T := total k r hr
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have := sum_pos (fun i _ => pos i) ⟨v, mem_univ v⟩
  linarith

/-- For `k = b - a ≤ 2` every inequality is an equality: balanced degrees, and no missing page. -/
theorem rigid_small (n k : ℕ) (k2 : k ≤ 2) (hk : k ≤ n) (hV : Fintype.card V + 2 * k = 4 * n + 1)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (bad : ∀ i j, i ≠ j → (r i j = true → redPages r i j < n - k) ∧ (r i j = false → bluePages r i j < n)) :
    (∀ i, d r i = 0) ∧ ∀ i j, G r i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - 2 * k * s r i j := by
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * k + 1 := by omega
  have nn (i j : V) : 0 ≤ slack k r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge k n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - k) (by rw [hN]; ring)
  have dd (i : V) : 0 ≤ 3 * (d r i * d r i) + 2 * k * d r i ∧ (3 * (d r i * d r i) + 2 * k * d r i = 0 → d r i = 0) := by
    obtain ⟨t, ht⟩ := ev i
    have k2' : (k:ℤ) ≤ 2 := by exact_mod_cast k2
    have k0 : (0:ℤ) ≤ k := by positivity
    rw [ht]
    rcases lt_trichotomy t 0 with a | a | a
    · have : t ≤ -1 := by omega
      have : 0 < (-t) * (-(3 * t + k)) := mul_pos (by omega) (by omega)
      constructor
      · nlinarith
      · intro; nlinarith
    · simp [a]
    · have : 0 < t * (3 * t + k) := mul_pos a (by omega)
      constructor
      · nlinarith
      · intro; nlinarith
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sum_nonneg fun j _ => nn i j) (dd i).1)).1 (total k r hr)
  have rg (i : V) : d r i = 0 := (dd i).2 (by
    linarith [S i (mem_univ i), (dd i).1, sum_nonneg (s := univ) fun j _ => nn i j])
  have z (i j : V) : slack k r i j = 0 := by
    have a := S i (mem_univ i)
    rw [rg i] at a
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (by linarith) j (mem_univ j)
  exact ⟨rg, fun i j => by rw [rows_of_slack k r hr z i j, rg i, rg j]; ring⟩

/-- **Upper bound, difference 1** (Rousseau and Sheehan). -/
theorem upper1 (n : ℕ) (n1 : 1 ≤ n) (hV : Fintype.card V + 1 = 4 * n) : Forces (n - 1) n V := by
  intro r hr
  by_contra! bad
  obtain ⟨rg, rows⟩ := rigid_small n 1 (by norm_num) n1 (by omega) r hr bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 1 := by omega
  obtain ⟨q, hq⟩ := border r hr 0 1 (4 * n - 1) hN rg (fun i j => by rw [rows i j, hN]; push_cast; ring) (by norm_num) (by omega)
  have : (2 * (n:ℤ) - 1) ^ 2 = 2 * (2 * ((q - 2 * n) ^ 2 * n)) := by linarith
  have o : Odd ((2 * (n:ℤ) - 1) ^ 2) := Odd.pow ⟨n - 1, by ring⟩
  rw [this] at o
  obtain ⟨t, ht⟩ := o
  omega

/-- **Upper bound, difference 2** (Dai and Lin): `n = 6` is the only exception. -/
theorem upper2 (n : ℕ) (n2 : 2 ≤ n) (n6 : n ≠ 6) (hV : Fintype.card V + 3 = 4 * n) : Forces (n - 2) n V := by
  intro r hr
  by_contra! bad
  obtain ⟨rg, rows⟩ := rigid_small n 2 le_rfl n2 (by omega) r hr bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 3 := by omega
  obtain ⟨q, hq⟩ := border r hr 0 2 (4 * n - 3) hN rg (fun i j => by rw [rows i j, hN]; push_cast; ring) (by norm_num) (by omega)
  have e : (25:ℤ) = (4 * n + 1) * ((q - 2 * n + 1) ^ 2 - 4 * n + 9) := by linarith
  have dv : 4 * n + 1 ∣ 25 := by
    have : ((4 * n + 1 : ℕ) : ℤ) ∣ ((25 : ℕ) : ℤ) := ⟨(q - 2 * n + 1) ^ 2 - 4 * n + 9, by push_cast; exact e⟩
    exact_mod_cast this
  have le := Nat.le_of_dvd (by norm_num) dv
  have : n ≤ 6 := by omega
  interval_cases n <;> revert dv <;> first | decide | exact fun _ => n6 rfl
end General

/-! ## The mold: two complementary circles -/
section Mold
variable {m : ℕ} [NeZero m]

/-- Two circles of `m` points. Inside the first, the red distances are `A`; inside the second, the others;
    from the first to the second, the red steps are `B`. -/
def mold (A B : ZMod m → Bool) (p q : ZMod m × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => A (q.1 - p.1)
  | false, true  => B (q.1 - p.1)
  | true,  false => B (p.1 - q.1)
  | true,  true  => !A (q.1 - p.1)

/-- `+1` on `A`, `-1` off `A`, `0` at the center. -/
def P0 (A : ZMod m → Bool) (x : ZMod m) : ℤ := if x = 0 then 0 else if A x then 1 else -1

/-- The value at the center: `r = 2|A| - m + 1`. -/
def center (A : ZMod m → Bool) : ℤ := ∑ x, P0 A x

/-- First word: `+1` on `A`, `-1` off `A`, and `r` at the center. -/
def wordP (A : ZMod m → Bool) (x : ZMod m) : ℤ := if x = 0 then center A else if A x then 1 else -1

/-- Second word: `+1` on `B`, `-1` off `B`. -/
def wordQ (B : ZMod m → Bool) (x : ZMod m) : ℤ := if B x then 1 else -1

/-- How much a word looks like itself turned by `j` places. -/
def corr (F : ZMod m → ℤ) (j : ZMod m) : ℤ := ∑ i, F i * F (i + j)

/-- No red `B_a` and no blue `B_b`. -/
def Avoids {V : Type} [Fintype V] [DecidableEq V] (a b : ℕ) (r : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (r x y = true → redPages r x y < a) ∧ (r x y = false → bluePages r x y < b)

omit [NeZero m] in
theorem mold_symm (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (p q : ZMod m × Bool) : mold A B p q = mold A B q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : A (c - a) = A (a - c) := by rw [← neg_sub, hA]
  cases b <;> cases e <;> simp [mold, h]

omit [NeZero m] in
theorem P0_neg (A : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (x : ZMod m) : P0 A (-x) = P0 A x := by
  simp [P0, hA]

section entries
variable (A B : ZMod m → Bool) (x y : ZMod m)
omit [NeZero m] in
theorem s_ff : s (mold A B) (x, false) (y, false) = P0 A (y - x) := by
  by_cases h : x = y
  · simp [s, P0, h]
  · simp [s, P0, h, mold, sub_eq_zero, Ne.symm h]
omit [NeZero m] in
theorem s_ft : s (mold A B) (x, false) (y, true) = wordQ B (y - x) := by simp [s, wordQ, mold]
omit [NeZero m] in
theorem s_tf : s (mold A B) (x, true) (y, false) = wordQ B (x - y) := by simp [s, wordQ, mold]
omit [NeZero m] in
theorem s_tt : s (mold A B) (x, true) (y, true) = -P0 A (y - x) := by
  by_cases h : x = y
  · simp [s, P0, h]
  · cases e : A (y - x) <;> simp [s, P0, h, mold, sub_eq_zero, Ne.symm h, e]
end entries

theorem sum_shift (F : ZMod m → ℤ) (x : ZMod m) : ∑ k, F (k - x) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.subRight x) F
theorem sum_flip (F : ZMod m → ℤ) (x : ZMod m) : ∑ k, F (x - k) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.subLeft x) F

theorem d_f (A B : ZMod m → Bool) (x : ZMod m) : d (mold A B) (x, false) = center A + ∑ k, wordQ B k := by
  unfold d
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, sum_add_distrib]
  rw [sum_shift, sum_shift, add_comm]; rfl
theorem d_t (A B : ZMod m → Bool) (x : ZMod m) : d (mold A B) (x, true) = -center A + ∑ k, wordQ B k := by
  unfold d
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_tf, s_tt, sum_add_distrib, sum_neg_distrib]
  rw [sum_shift, sum_flip]; rfl

theorem G_ff (A B : ZMod m → Bool) (x y : ZMod m) :
    G (mold A B) (x, false) (y, false) = corr (P0 A) (y - x) + corr (wordQ B) (y - x) := by
  unfold G corr
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
theorem G_tt (A B : ZMod m → Bool) (x y : ZMod m) :
    G (mold A B) (x, true) (y, true) = corr (P0 A) (y - x) + corr (wordQ B) (y - x) := by
  unfold G corr
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_tf, s_tt, sum_add_distrib, neg_mul_neg]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
  · rw [← Equiv.sum_comp (Equiv.subLeft x)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.subLeft_apply]; congr 2 <;> ring
theorem G_ft (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (x y : ZMod m) :
    G (mold A B) (x, false) (y, true) = 0 := by
  unfold G
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, s_tf, s_tt, sum_add_distrib]
  have e : ∑ k, wordQ B (k - x) * -P0 A (k - y) = -∑ k, P0 A (k - x) * wordQ B (y - k) := by
    rw [← sum_neg_distrib, ← Equiv.sum_comp (Equiv.subLeft (x + y))]
    refine sum_congr rfl fun k _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show x + y - k - x = y - k by ring, show x + y - k - y = -(k - x) by ring, P0_neg A hA]
    ring
  rw [e]; ring

/-- Putting `r` at the center only adds `2r` or `-2r`. -/
theorem corr_center (A : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (j : ZMod m) (hj : j ≠ 0) :
    corr (wordP A) j = corr (P0 A) j + 2 * center A * P0 A j := by
  have w (x : ZMod m) : wordP A x = P0 A x + if x = 0 then center A else 0 := by
    unfold wordP P0; split_ifs <;> simp
  have t (i : ZMod m) : wordP A i * wordP A (i + j) = P0 A i * P0 A (i + j)
      + (if i = 0 then center A * P0 A j else 0) + (if i = -j then center A * P0 A (-j) else 0) := by
    rw [w, w]
    by_cases a : i = 0
    · subst i; simp [hj, P0]
    by_cases b : i = -j
    · subst i; simp [hj, P0]
    have : i + j ≠ 0 := fun h => b (eq_neg_of_add_eq_zero_left h)
    simp [a, b, this]
  unfold corr
  rw [sum_congr rfl fun i _ => t i, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', P0_neg A hA]
  simp; ring

theorem sum_Q (B : ZMod m → Bool) (a b : ℕ) (hm : a + b = m) (hB : (univ.filter (fun x => B x = true)).card = a) :
    ∑ k, wordQ B k = (a:ℤ) - b := by
  have e (k : ZMod m) : wordQ B k = 2 * (if B k = true then 1 else 0) - 1 := by unfold wordQ; split_ifs <;> norm_num
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum]
  have : (∑ k, if B k = true then (1:ℤ) else 0) = a := by rw [← hB, card_filter]; push_cast; rfl
  rw [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← hm]
  push_cast; ring

/-- Inside a circle, the pages are the maximum plus a quarter of the sum of the two correlations. -/
theorem pages_inside (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a) (e : Bool) (x y : ZMod m) (h : x ≠ y) :
    4 * (if mold A B (x, e) (y, e) then (redPages (mold A B) (x, e) (y, e) : ℤ) - (a - 1)
      else bluePages (mold A B) (x, e) (y, e) - (b - 1)) = corr (wordP A) (y - x) + corr (wordQ B) (y - x) := by
  have hc : (Fintype.card (ZMod m × Bool) : ℤ) = 2 * (a + b) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, ← hm]; push_cast; ring
  have p := pages (mold A B) (mold_symm A B hA) (x, e) (y, e) (by simp [h])
  have Q := sum_Q B a b hm hB
  have yx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [corr_center A hA _ yx]
  rw [hc] at p
  cases e
  · rw [d_f, d_f, G_ff, Q, s_ff] at p
    cases u : A (y - x)
    · have r1 : mold A B (x, false) (y, false) = false := by simp [mold, u]
      have r2 : P0 A (y - x) = -1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [Bool.false_eq_true, ↓reduceIte] at p ⊢; linarith
    · have r1 : mold A B (x, false) (y, false) = true := by simp [mold, u]
      have r2 : P0 A (y - x) = 1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [↓reduceIte] at p ⊢; linarith
  · rw [d_t, d_t, G_tt, Q, s_tt] at p
    cases u : A (y - x)
    · have r1 : mold A B (x, true) (y, true) = true := by simp [mold, u]
      have r2 : P0 A (y - x) = -1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [↓reduceIte] at p ⊢; linarith
    · have r1 : mold A B (x, true) (y, true) = false := by simp [mold, u]
      have r2 : P0 A (y - x) = 1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [Bool.false_eq_true, ↓reduceIte] at p ⊢; linarith

/-- **The rule.** The mold avoids both books iff the two words, together, never look like themselves when turned. -/
theorem rule (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a) :
    Avoids a b (mold A B) ↔ ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0 := by
  have hc : (Fintype.card (ZMod m × Bool) : ℤ) = 2 * (a + b) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, ← hm]; push_cast; ring
  have hs := mold_symm A B hA
  have pg (x y : ZMod m × Bool) (h : x ≠ y) := pages (mold A B) hs x y h
  have Q := sum_Q B a b hm hB
  have inside := pages_inside a b hm A B hA hB
  -- between the circles: always exactly the maximum
  have cross (x y : ZMod m) :
      (mold A B (x, false) (y, true) = true → (redPages (mold A B) (x, false) (y, true) : ℤ) = a - 1) ∧
      (mold A B (x, false) (y, true) = false → (bluePages (mold A B) (x, false) (y, true) : ℤ) = b - 1) := by
    have p := pg (x, false) (y, true) (by simp)
    rw [hc, d_f, d_t, G_ft A B hA, Q, s_ft] at p
    constructor <;> intro u <;> rw [u] at p <;> have v : B (y - x) = _ := u
    · simp only [wordQ, v, ↓reduceIte] at p; linarith
    · simp only [wordQ, v, Bool.false_eq_true, ↓reduceIte] at p; linarith
  constructor
  · intro h j hj
    have i := inside false 0 j (Ne.symm hj)
    have g := h (0, false) (j, false) (by simp [Ne.symm hj])
    rw [sub_zero] at i
    rw [← i]
    cases u : mold A B (0, false) (j, false)
    · have := g.2 u; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := g.1 u; simp only [↓reduceIte]; omega
  · rintro h ⟨x, e⟩ ⟨y, f⟩ hxy
    by_cases ef : e = f
    · subst f
      have ne : x ≠ y := fun h => hxy (by rw [h])
      have i := inside e x y ne
      have g := h (y - x) (sub_ne_zero.2 (Ne.symm ne))
      rw [← i] at g
      constructor <;> intro u <;> rw [u] at g
      · simp only [↓reduceIte] at g; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at g; omega
    · have sym (c : Bool) (u v : ZMod m × Bool) : pagesOf c (mold A B) u v = pagesOf c (mold A B) v u := by
        unfold pagesOf; congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; tauto
      cases e <;> cases f
      · exact absurd rfl ef
      · have c := cross x y
        exact ⟨fun u => by have := c.1 u; omega, fun u => by have := c.2 u; omega⟩
      · have c := cross y x
        have e1 : redPages (mold A B) (x, true) (y, false) = redPages (mold A B) (y, false) (x, true) := sym true _ _
        have e2 : bluePages (mold A B) (x, true) (y, false) = bluePages (mold A B) (y, false) (x, true) := sym false _ _
        rw [hs, e1, e2]
        exact ⟨fun u => by have := c.1 u; omega, fun u => by have := c.2 u; omega⟩
      · exact absurd rfl ef

theorem corr_sum (F : ZMod m → ℤ) : ∑ j, corr F j = (∑ i, F i) ^ 2 := by
  unfold corr
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ => congrArg (F i * ·) (Equiv.sum_comp (Equiv.addLeft i) F)

/-- **The budget.** The correlations off the center add up to `d² + 3r² - (2(a+b) - 1)`. -/
theorem budget (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool)
    (hB : (univ.filter (fun x => B x = true)).card = a) :
    ∑ j ∈ univ.erase 0, (corr (wordP A) j + corr (wordQ B) j)
      = ((b:ℤ) - a) ^ 2 + 3 * center A ^ 2 - (2 * (a + b) - 1) := by
  have all : ∑ j, (corr (wordP A) j + corr (wordQ B) j) = (2 * center A) ^ 2 + ((a:ℤ) - b) ^ 2 := by
    rw [sum_add_distrib, corr_sum, corr_sum, sum_Q B a b hm hB]
    congr 2
    have w (x : ZMod m) : wordP A x = P0 A x + if x = 0 then center A else 0 := by
      unfold wordP P0; split_ifs <;> simp
    rw [sum_congr rfl fun x _ => w x, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    change center A + center A = _; ring
  have mm : ((m:ℕ):ℤ) = a + b := by rw [← hm]; push_cast; ring
  have z1 : corr (wordP A) 0 = center A ^ 2 + (a + b - 1) := by
    unfold corr
    have w (x : ZMod m) : wordP A x * wordP A (x + 0) = 1 + if x = 0 then center A ^ 2 - 1 else 0 := by
      rw [add_zero]; unfold wordP; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => w x, sum_add_distrib, sum_ite_eq']
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ, ↓reduceIte, mm]; ring
  have z2 : corr (wordQ B) 0 = a + b := by
    unfold corr
    have w (x : ZMod m) : wordQ B x * wordQ B (x + 0) = 1 := by rw [add_zero]; unfold wordQ; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => w x]
    simp [ZMod.card, mm]
  have := add_sum_erase univ (fun j => corr (wordP A) j + corr (wordQ B) j) (mem_univ (0 : ZMod m))
  rw [all] at this
  simp only [z1, z2] at this
  linarith

/-- **The parabola.** -/
theorem parabola (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) :
    ((b:ℤ) - a) ^ 2 + 3 * center A ^ 2 ≤ 2 * (a + b) - 1 := by
  have := budget a b hm A B hB
  have := sum_nonpos (s := univ.erase (0 : ZMod m)) fun j hj => h j (ne_of_mem_erase hj)
  linarith

/-- The mold gives the lower bound `2(a+b) + 1`. -/
theorem lower_mold (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) (M : ℕ) (hM : Forces a b (Fin M)) : 2 * (a + b) + 1 ≤ M := by
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  obtain ⟨x, y, hxy, hb⟩ := hM.mono f (mold A B) (mold_symm A B hA)
  have g := (rule a b hm A B hA hB).2 h x y hxy
  rcases hb with ⟨e, l⟩ | ⟨e, l⟩
  · exact absurd (g.1 e) (not_lt.2 l)
  · exact absurd (g.2 e) (not_lt.2 l)

/-- **General theorem, part 1.** One solution of the rule pins `R(B_a, B_b)` to two consecutive values,
    for all `a` and `b`. -/
theorem general (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) :
    BookRamsey a b (2 * (a + b) + 1) ∨ BookRamsey a b (2 * (a + b) + 2) := by
  have lo := lower_mold a b hm A B hA hB h
  have up : Forces a b (Fin (2 * (a + b) + 2)) := by
    refine upper_general a b (Fintype.card_fin _) ?_
    have := parabola a b hm A B hB h
    nlinarith [sq_nonneg (center A)]
  by_cases f : Forces a b (Fin (2 * (a + b) + 1))
  · exact Or.inl ⟨f, fun M hM => lo M hM⟩
  · refine Or.inr ⟨up, fun M hM => ?_⟩
    have l := lo M hM
    rcases Nat.lt_or_ge M (2 * (a + b) + 2) with c | c
    · have : M = 2 * (a + b) + 1 := by omega
      subst this; exact absurd hM f
    · exact c
end Mold

/-! ## No symmetric conference matrix -/
section Conference
open Matrix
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
end Conference

/-! ## Difference 0, and the exact value -/
section Equal
variable {V : Type} [Fintype V] [DecidableEq V]
open Matrix

/-- The signed matrix with a row and a column of ones and a zero corner. -/
def framed (r : V → V → Bool) : Matrix (Option V) (Option V) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => s r i j

/-- **Upper bound, difference 0** (Rousseau and Sheehan): a coloring of `4n + 1` points without the books would be
    a conference graph, and `4n + 1` would be a sum of two squares. -/
theorem upper0 (n p q : ℕ) (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * n + 1 = p * q) (hq : ¬ p ∣ q)
    (hV : Fintype.card V = 4 * n + 1) : Forces n n V := by
  intro r hr
  by_contra! bad
  obtain ⟨zero, rows⟩ := rigid_small n 0 (by norm_num) (Nat.zero_le _) (by omega) r hr bad
  have sym (i j : Option V) : framed r i j = framed r j i := by
    cases i <;> cases j <;> simp [framed, s_symm hr]
  have CC : framed r * framed r = (4 * n + 1 : ℤ) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext i j
    rw [mul_apply, Fintype.sum_option, smul_apply, one_apply]
    have z (i : V) : ∑ k, s r i k = 0 := zero i
    have z' (j : V) : ∑ k, s r k j = 0 := by rw [← zero j]; exact sum_congr rfl fun k _ => s_symm hr k j
    have g (i j : V) : ∑ k, s r i k * s r k j = (if i = j then (4 * n + 1 : ℤ) else 0) - 1 := by
      have := rows i j
      rw [hV] at this
      unfold G at this
      rw [sum_congr rfl fun k _ => by rw [s_symm hr k j], this]; push_cast; ring
    cases i with
    | none => cases j with
      | none => simp [framed, hV]
      | some j => simp [framed, z']
    | some i => cases j with
      | none => simp [framed, z]
      | some j =>
        simp only [framed, g i j, Option.some.injEq, smul_eq_mul]
        split_ifs <;> ring
  refine no_conference (framed r) sym n (by rw [Fintype.card_option, hV]) (4 * n + 1) (fun x => ?_)
    p pp p3 q (by exact_mod_cast hp) (by exact_mod_cast hq)
  rw [mulVec_mulVec, CC, smul_mulVec, one_mulVec]
end Equal

/-- When the upper bound `2(a+b) + 1` is a theorem, by the difference `b - a`. -/
def Closed (a b : ℕ) : Prop :=
  (a = b ∧ ∃ p q : ℕ, p.Prime ∧ p % 4 = 3 ∧ 4 * b + 1 = p * q ∧ ¬ p ∣ q) ∨
  a + 1 = b ∨ (a + 2 = b ∧ b ≠ 6) ∨ (a + 3 = b ∧ ¬ IsSquare (b - 1)) ∨ (a + 4 = b ∧ Even b ∧ b ≠ 70)

theorem upper_closed (a b : ℕ) (ha : 1 ≤ a) (h : Closed a b) : Forces a b (Fin (2 * (a + b) + 1)) := by
  rcases h with ⟨e, p, q, pp, p3, hp, hq⟩ | e | ⟨e, h6⟩ | ⟨e, sq⟩ | ⟨e, ev, h70⟩
  · subst e; exact upper0 a p q pp p3 hp hq (by rw [Fintype.card_fin]; ring)
  · obtain rfl : a = b - 1 := by omega
    exact upper1 b (by omega) (by rw [Fintype.card_fin]; omega)
  · obtain rfl : a = b - 2 := by omega
    exact upper2 b (by omega) h6 (by rw [Fintype.card_fin]; omega)
  · obtain rfl : a = b - 3 := by omega
    exact upper3 b (by rw [Fintype.card_fin]; omega) sq
  · obtain rfl : a = b - 4 := by omega
    exact upper4 b (by rw [Fintype.card_fin]; omega) (by omega) ev h70

/-- **General theorem, part 2.** For differences 0 to 4, one solution of the rule gives the exact value:
    twice the sum of the books, plus one. -/
theorem general_exact {m : ℕ} [NeZero m] (a b : ℕ) (ha : 1 ≤ a) (hm : a + b = m) (A B : ZMod m → Bool)
    (hA : ∀ x, A (-x) = A x) (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) (c : Closed a b) :
    BookRamsey a b (2 * (a + b) + 1) :=
  ⟨upper_closed a b ha c, fun M hM => lower_mold a b hm A B hA hB h M hM⟩

/-! ## From the finite check to the rule -/
section Cases
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem red_off (A B : ℕ) (p q : ZMod m × Bool) (h : p ≠ q) : red A B p q = mold (bit A) (bit B) p q := by
  obtain ⟨x, e⟩ := p; obtain ⟨y, f⟩ := q
  cases e <;> cases f <;> try rfl
  have : y ≠ x := fun u => h (by rw [u])
  simp [red, mold, this]

theorem pages_red (c : Bool) (A B : ℕ) (p q : ZMod m × Bool) :
    pagesOf c (red A B) p q = pagesOf c (mold (bit A) (bit B)) p q := by
  unfold pagesOf
  congr 1
  refine filter_congr fun z _ => ?_
  constructor
  · rintro ⟨a, b, u, v⟩; exact ⟨a, b, by rw [← red_off A B p z a.symm, u], by rw [← red_off A B q z b.symm, v]⟩
  · rintro ⟨a, b, u, v⟩; exact ⟨a, b, by rw [red_off A B p z a.symm, u], by rw [red_off A B q z b.symm, v]⟩

/-- The finite check on the binary numbers gives the rule for the two words. -/
theorem rule_of_check (A B C a b : ℕ) (hm : a + b = m) (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (hB : (univ.filter (fun x : ZMod m => bit B x = true)).card = a) (nb : NbOk m A B C)
    (hc : check m A B C a b = true) :
    ∀ j ≠ 0, corr (wordP (m := m) (bit A)) j + corr (wordQ (m := m) (bit B)) j ≤ 0 := by
  intro j hj
  have ne : ((0 : ZMod m), false) ≠ (j, false) := by simp [Ne.symm hj]
  have g := good_of_check A B C a b nb hc false (j, false) ne.symm
  rw [red_off A B _ _ ne] at g
  simp only [redPages, bluePages, pages_red] at g
  have i := pages_inside a b hm (bit A) (bit B) hA hB false 0 j (Ne.symm hj)
  rw [sub_zero] at i
  rw [← i]
  cases u : mold (bit A) (bit B) ((0 : ZMod m), false) (j, false)
  · have := g.2 u; simp only [Bool.false_eq_true, ↓reduceIte, bluePages]; omega
  · have := g.1 u; simp only [↓reduceIte, redPages]; omega

theorem card_bit (B : ℕ) : (univ.filter (fun x : ZMod m => bit B x = true)).card = pop m B := by
  rw [card_filter, pop_eq]
  refine sum_nbij ZMod.val (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun x _ y _ h => ZMod.val_injective m h)
    (fun z hz => ?_) (fun x _ => rfl)
  exact ⟨(z : ZMod m), mem_coe.2 (mem_univ _), ZMod.val_natCast_of_lt (mem_range.1 (mem_coe.1 hz))⟩

/-- Each case below is this instance of the general theorem. -/
theorem exact_case (A B C a b : ℕ) (ha : 1 ≤ a) (hm : a + b = m) (cl : Closed a b)
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (hB : pop m B = a)
    (nb : NbOk m A B C) (hc : check m A B C a b = true) : BookRamsey a b (2 * (a + b) + 1) :=
  general_exact a b ha hm (bit A) (bit B) hA ((card_bit B).trans hB)
    (rule_of_check A B C a b hm hA ((card_bit B).trans hB) nb hc) cl
end Cases

/-! ## Both values of `general` occur -/
section Both

/-- A coloring of `Fin N` given by its rows as binary numbers. -/
def rowsColoring (R : List ℕ) {N : ℕ} (i j : Fin N) : Bool := Nat.testBit (R.getD i.val 0) j.val

theorem second_value (a b : ℕ) (R : List ℕ) (h : ((b:ℤ) - a) ^ 2 < 3 * (2 * (a + b) + 1))
    (sy : ∀ i j : Fin (2 * (a + b) + 1), rowsColoring R i j = rowsColoring R j i)
    (ok : ∀ i j : Fin (2 * (a + b) + 1), i ≠ j → (rowsColoring R i j = true → redPages (rowsColoring R) i j < a) ∧
      (rowsColoring R i j = false → bluePages (rowsColoring R) i j < b)) :
    BookRamsey a b (2 * (a + b) + 2) := by
  refine ⟨upper_general a b (Fintype.card_fin _) h, fun M hM => ?_⟩
  by_contra lt
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin M) ≤ Fintype.card (Fin (2 * (a + b) + 1)) by
    rw [Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨x, y, hxy, hb⟩ := hM.mono f (rowsColoring R) sy
  rcases hb with ⟨e, l⟩ | ⟨e, l⟩
  · exact absurd ((ok x y hxy).1 e) (not_lt.2 l)
  · exact absurd ((ok x y hxy).2 e) (not_lt.2 l)

/-- the pentagon -/
theorem ramsey_B1_B1_eq_6 : BookRamsey 1 1 6 :=
  second_value 1 1 [18, 5, 10, 20, 9] (by norm_num) (by decide +kernel) (by decide +kernel)
/-- pairs of six points, red when disjoint -/
theorem ramsey_B2_B5_eq_16 : BookRamsey 2 5 16 :=
  second_value 2 5 [32256, 29120, 19872, 11104, 5856, 28700, 19482, 10774, 5646, 16793, 8533, 4301, 2355, 1195, 615] (by norm_num) (by decide +kernel) (by decide +kernel)
/-- pairs of seven points, red when disjoint -/
theorem ramsey_B4_B6_eq_22 : BookRamsey 4 6 22 :=
  second_value 4 6 [2095104, 2066304, 1865536, 1273536, 712128, 375744, 2064444, 1863738, 1271862, 710702, 374814, 1836857, 1246901, 689581, 361373, 1074803, 546155, 275291, 150759, 76503, 39375] (by norm_num) (by decide +kernel) (by decide +kernel)
end Both

/-! ### `R(B_32, B_32) = 2·(32+32) + 1 = 129` -/
namespace A32B32
def listA : List ℕ := [4, 6, 7, 8, 14, 15, 16, 19, 20, 21, 23, 24, 25, 27, 30, 32, 34, 37, 39, 40, 41, 43, 44, 45, 48, 49, 50, 56, 57, 58, 60]
def listB : List ℕ := [2, 5, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 29, 30, 33, 34, 37, 39, 45, 48, 49, 51, 53, 54, 56, 57, 59, 62]
def A : ℕ := 1659360568835424720
def B : ℕ := 5434473274332388260
/-- the opposites of `B` -/
def C : ℕ := 5454966411884080548
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 31 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 64, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 64 B = 32 := by decide +kernel
theorem neighbors : NbOk 64 A B C := by decide +kernel
theorem checked : check 64 A B C 32 32 = true := by decide +kernel
end A32B32
theorem ramsey_B32_B32_eq_129 : BookRamsey 32 32 129 :=
  exact_case (m := 64) A32B32.A A32B32.B A32B32.C 32 32 (by norm_num) rfl (Or.inl ⟨rfl, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩) A32B32.symm A32B32.size A32B32.neighbors A32B32.checked

/-! ### `R(B_35, B_35) = 2·(35+35) + 1 = 141` -/
namespace A35B35
def listA : List ℕ := [4, 5, 8, 11, 13, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 38, 39, 42, 43, 44, 45, 46, 48, 49, 50, 52, 54, 57, 59, 62, 65, 66]
def listB : List ℕ := [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 17, 20, 21, 24, 26, 27, 29, 35, 36, 39, 40, 41, 46, 48, 49, 51, 54, 55, 58, 60, 62, 64, 66, 68, 69]
def A : ℕ := 116037351895083591984
def B : ℕ := 983787487546936802847
/-- the opposites of `B` -/
def C : ℕ := 1111283010313407534423
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 34 ∧ listB.length = 35 := by decide +kernel
theorem symm : ∀ x : ZMod 70, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 70 B = 35 := by decide +kernel
theorem neighbors : NbOk 70 A B C := by decide +kernel
theorem checked : check 70 A B C 35 35 = true := by decide +kernel
end A35B35
theorem ramsey_B35_B35_eq_141 : BookRamsey 35 35 141 :=
  exact_case (m := 70) A35B35.A A35B35.B A35B35.C 35 35 (by norm_num) rfl (Or.inl ⟨rfl, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩) A35B35.symm A35B35.size A35B35.neighbors A35B35.checked

/-! ### `R(B_40, B_40) = 2·(40+40) + 1 = 161` -/
namespace A40B40
def listA : List ℕ := [2, 3, 6, 12, 14, 16, 18, 20, 21, 23, 26, 27, 28, 29, 30, 31, 33, 34, 39, 40, 41, 46, 47, 49, 50, 51, 52, 53, 54, 57, 59, 60, 62, 64, 66, 68, 74, 77, 78]
def listB : List ℕ := [4, 7, 8, 11, 13, 14, 15, 17, 19, 20, 21, 22, 24, 29, 32, 33, 34, 36, 37, 38, 41, 46, 48, 49, 51, 52, 55, 56, 57, 59, 60, 62, 63, 66, 68, 71, 72, 73, 78, 79]
def A : ℕ := 472630550776807433785420
def B : ℕ := 923607406597284956924304
/-- the opposites of `B` -/
def C : ℕ := 90587135062928661042054
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 39 ∧ listB.length = 40 := by decide +kernel
theorem symm : ∀ x : ZMod 80, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 80 B = 40 := by decide +kernel
theorem neighbors : NbOk 80 A B C := by decide +kernel
theorem checked : check 80 A B C 40 40 = true := by decide +kernel
end A40B40
theorem ramsey_B40_B40_eq_161 : BookRamsey 40 40 161 :=
  exact_case (m := 80) A40B40.A A40B40.B A40B40.C 40 40 (by norm_num) rfl (Or.inl ⟨rfl, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩) A40B40.symm A40B40.size A40B40.neighbors A40B40.checked

/-! ### `R(B_44, B_44) = 2·(44+44) + 1 = 177` -/
namespace A44B44
def listA : List ℕ := [1, 3, 5, 6, 10, 15, 17, 18, 21, 24, 25, 26, 27, 31, 32, 34, 35, 36, 37, 38, 39, 44, 49, 50, 51, 52, 53, 54, 56, 57, 61, 62, 63, 64, 67, 70, 71, 73, 78, 82, 83, 85, 87]
def listB : List ℕ := [1, 2, 5, 6, 7, 10, 14, 16, 21, 23, 24, 29, 30, 31, 35, 36, 39, 40, 42, 44, 45, 46, 47, 48, 50, 51, 53, 54, 57, 58, 59, 61, 63, 64, 67, 69, 71, 73, 74, 81, 84, 85, 86, 87]
def A : ℕ := 208250641349702805143061610
def B : ℕ := 292591512614358107094598886
/-- the opposites of `B` -/
def C : ℕ := 249364766065382888064073886
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 43 ∧ listB.length = 44 := by decide +kernel
theorem symm : ∀ x : ZMod 88, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 88 B = 44 := by decide +kernel
theorem neighbors : NbOk 88 A B C := by decide +kernel
theorem checked : check 88 A B C 44 44 = true := by decide +kernel
end A44B44
theorem ramsey_B44_B44_eq_177 : BookRamsey 44 44 177 :=
  exact_case (m := 88) A44B44.A A44B44.B A44B44.C 44 44 (by norm_num) rfl (Or.inl ⟨rfl, 3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩) A44B44.symm A44B44.size A44B44.neighbors A44B44.checked

/-! ### `R(B_52, B_52) = 2·(52+52) + 1 = 209` -/
namespace A52B52
def listA : List ℕ := [1, 2, 3, 4, 8, 9, 10, 12, 14, 15, 18, 22, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 43, 46, 51, 52, 53, 58, 61, 68, 69, 71, 72, 73, 75, 77, 78, 80, 81, 82, 86, 89, 90, 92, 94, 95, 96, 100, 101, 102, 103]
def listB : List ℕ := [0, 1, 2, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 21, 24, 25, 26, 28, 31, 33, 36, 37, 40, 42, 44, 46, 47, 48, 49, 55, 58, 59, 63, 65, 66, 69, 71, 72, 73, 74, 77, 79, 81, 84, 85, 86, 87, 89, 99, 101, 102]
def A : ℕ := 19160303300315116382715296143134
def B : ℕ := 8240641223258967866393355598743
/-- the opposites of `B` -/
def C : ℕ := 16775259975961728257512169177133
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 51 ∧ listB.length = 52 := by decide +kernel
theorem symm : ∀ x : ZMod 104, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 104 B = 52 := by decide +kernel
theorem neighbors : NbOk 104 A B C := by decide +kernel
theorem checked : check 104 A B C 52 52 = true := by decide +kernel
end A52B52
theorem ramsey_B52_B52_eq_209 : BookRamsey 52 52 209 :=
  exact_case (m := 104) A52B52.A A52B52.B A52B52.C 52 52 (by norm_num) rfl (Or.inl ⟨rfl, 11, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩) A52B52.symm A52B52.size A52B52.neighbors A52B52.checked

/-! ### `R(B_62, B_62) = 2·(62+62) + 1 = 249` -/
namespace A62B62
def listA : List ℕ := [1, 3, 5, 6, 9, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 28, 30, 38, 39, 42, 44, 45, 47, 49, 52, 53, 54, 58, 59, 60, 62, 64, 65, 66, 70, 71, 72, 75, 77, 79, 80, 82, 85, 86, 94, 96, 98, 99, 101, 102, 107, 108, 109, 110, 111, 112, 115, 118, 119, 121, 123]
def listB : List ℕ := [0, 1, 4, 5, 8, 9, 13, 19, 20, 22, 23, 24, 25, 31, 32, 36, 38, 39, 40, 43, 45, 47, 54, 56, 59, 64, 65, 66, 69, 71, 72, 73, 74, 76, 77, 79, 82, 83, 89, 91, 94, 95, 97, 98, 99, 100, 101, 103, 104, 107, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123]
def A : ℕ := 14340970319796022645297060099876188778
def B : ℕ := 18525014774606288215034060926434681651
/-- the opposites of `B` -/
def C : ℕ := 12754947602902456854240190548019412727
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 61 ∧ listB.length = 62 := by decide +kernel
theorem symm : ∀ x : ZMod 124, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 124 B = 62 := by decide +kernel
theorem neighbors : NbOk 124 A B C := by decide +kernel
theorem checked : check 124 A B C 62 62 = true := by decide +kernel
end A62B62
theorem ramsey_B62_B62_eq_249 : BookRamsey 62 62 249 :=
  exact_case (m := 124) A62B62.A A62B62.B A62B62.C 62 62 (by norm_num) rfl (Or.inl ⟨rfl, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩) A62B62.symm A62B62.size A62B62.neighbors A62B62.checked

/-! ### `R(B_63, B_64) = 2·(63+64) + 1 = 255` -/
namespace A63B64
def listA : List ℕ := [1, 2, 4, 5, 10, 11, 12, 13, 14, 16, 19, 21, 22, 25, 26, 27, 29, 30, 32, 34, 35, 38, 39, 40, 47, 51, 54, 57, 58, 59, 61, 66, 68, 69, 70, 73, 76, 80, 87, 88, 89, 92, 93, 95, 97, 98, 100, 101, 102, 105, 106, 108, 111, 113, 114, 115, 116, 117, 122, 123, 125, 126]
def listB : List ℕ := [0, 2, 6, 7, 8, 10, 11, 13, 14, 17, 18, 21, 23, 24, 25, 26, 27, 28, 30, 31, 33, 35, 39, 40, 44, 46, 52, 53, 56, 57, 58, 60, 62, 63, 73, 74, 75, 76, 80, 82, 83, 84, 86, 88, 90, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 110, 115, 117, 120, 121, 125, 126]
def A : ℕ := 143881597715917653354840598321151179830
def B : ℕ := 131802713314275031768261351396992249285
/-- the opposites of `B` -/
def C : ℕ := 47470046315599332641139755454132524231
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 62 ∧ listB.length = 63 := by decide +kernel
theorem symm : ∀ x : ZMod 127, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 127 B = 63 := by decide +kernel
theorem neighbors : NbOk 127 A B C := by decide +kernel
theorem checked : check 127 A B C 63 64 = true := by decide +kernel
end A63B64
theorem ramsey_B63_B64_eq_255 : BookRamsey 63 64 255 :=
  exact_case (m := 127) A63B64.A A63B64.B A63B64.C 63 64 (by norm_num) rfl (Or.inr (Or.inl rfl)) A63B64.symm A63B64.size A63B64.neighbors A63B64.checked

/-! ### `R(B_64, B_65) = 2·(64+65) + 1 = 259` -/
namespace A64B65
def listA : List ℕ := [3, 5, 6, 8, 10, 11, 13, 16, 17, 22, 23, 26, 28, 30, 31, 32, 35, 38, 39, 40, 42, 46, 47, 48, 49, 50, 51, 52, 53, 57, 59, 63, 66, 70, 72, 76, 77, 78, 79, 80, 81, 82, 83, 87, 89, 90, 91, 94, 97, 98, 99, 101, 103, 106, 107, 112, 113, 116, 118, 119, 121, 123, 124, 126]
def listB : List ℕ := [1, 5, 6, 7, 10, 12, 13, 15, 16, 19, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 42, 44, 45, 46, 49, 50, 51, 52, 56, 57, 58, 59, 61, 62, 63, 64, 65, 73, 74, 79, 83, 87, 88, 91, 95, 97, 99, 100, 102, 103, 106, 107, 109, 110, 111, 113, 120, 121, 123, 126, 128]
def A : ℕ := 120726351456722645005935073095036644712
def B : ℕ := 439989655161494606616933984867243898082
/-- the opposites of `B` -/
def C : ℕ := 378447115354098944784601928665690604362
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 64 ∧ listB.length = 64 := by decide +kernel
theorem symm : ∀ x : ZMod 129, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 129 B = 64 := by decide +kernel
theorem neighbors : NbOk 129 A B C := by decide +kernel
theorem checked : check 129 A B C 64 65 = true := by decide +kernel
end A64B65
theorem ramsey_B64_B65_eq_259 : BookRamsey 64 65 259 :=
  exact_case (m := 129) A64B65.A A64B65.B A64B65.C 64 65 (by norm_num) rfl (Or.inr (Or.inl rfl)) A64B65.symm A64B65.size A64B65.neighbors A64B65.checked

/-! ### `R(B_67, B_68) = 2·(67+68) + 1 = 271` -/
namespace A67B68
def listA : List ℕ := [1, 2, 11, 12, 13, 16, 18, 21, 24, 25, 27, 29, 31, 32, 33, 34, 36, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 64, 65, 70, 71, 75, 77, 78, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 99, 101, 102, 103, 104, 106, 108, 110, 111, 114, 117, 119, 122, 123, 124, 133, 134]
def listB : List ℕ := [0, 3, 6, 10, 11, 12, 13, 18, 21, 22, 23, 25, 26, 27, 30, 31, 32, 35, 37, 39, 41, 43, 47, 50, 51, 52, 56, 59, 60, 61, 67, 68, 69, 73, 74, 75, 77, 79, 80, 81, 84, 87, 90, 93, 95, 96, 98, 99, 102, 104, 107, 109, 111, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 125, 130, 131, 134]
def A : ℕ := 32705181483529306822224145093262789916678
def B : ℕ := 25925167610027412630556651411892919876681
/-- the opposites of `B` -/
def C : ℕ := 6205041128208707510415563990068148827187
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 66 ∧ listB.length = 67 := by decide +kernel
theorem symm : ∀ x : ZMod 135, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 135 B = 67 := by decide +kernel
theorem neighbors : NbOk 135 A B C := by decide +kernel
theorem checked : check 135 A B C 67 68 = true := by decide +kernel
end A67B68
theorem ramsey_B67_B68_eq_271 : BookRamsey 67 68 271 :=
  exact_case (m := 135) A67B68.A A67B68.B A67B68.C 67 68 (by norm_num) rfl (Or.inr (Or.inl rfl)) A67B68.symm A67B68.size A67B68.neighbors A67B68.checked

/-! ### `R(B_72, B_73) = 2·(72+73) + 1 = 291` -/
namespace A72B73
def listA : List ℕ := [1, 6, 8, 9, 15, 20, 22, 23, 24, 25, 26, 27, 28, 32, 35, 36, 38, 39, 41, 42, 45, 46, 47, 49, 50, 51, 54, 56, 58, 60, 61, 64, 66, 67, 69, 71, 74, 76, 78, 79, 81, 84, 85, 87, 89, 91, 94, 95, 96, 98, 99, 100, 103, 104, 106, 107, 109, 110, 113, 117, 118, 119, 120, 121, 122, 123, 125, 130, 136, 137, 139, 144]
def listB : List ℕ := [0, 1, 2, 8, 9, 10, 12, 14, 18, 19, 20, 22, 24, 25, 28, 31, 34, 37, 39, 42, 43, 45, 49, 50, 51, 55, 56, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 81, 89, 90, 93, 94, 97, 100, 101, 102, 105, 106, 107, 109, 110, 111, 113, 116, 118, 122, 127, 128, 129, 132, 133, 134, 135, 137, 143]
def A : ℕ := 23260405122645845728897393395104732683469634
def B : ℕ := 11407461674990683186368394818431407875708679
/-- the opposites of `B` -/
def C : ℕ := 33769934651754046545493679430902156769049861
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 72 ∧ listB.length = 72 := by decide +kernel
theorem symm : ∀ x : ZMod 145, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 145 B = 72 := by decide +kernel
theorem neighbors : NbOk 145 A B C := by decide +kernel
theorem checked : check 145 A B C 72 73 = true := by decide +kernel
end A72B73
theorem ramsey_B72_B73_eq_291 : BookRamsey 72 73 291 :=
  exact_case (m := 145) A72B73.A A72B73.B A72B73.C 72 73 (by norm_num) rfl (Or.inr (Or.inl rfl)) A72B73.symm A72B73.size A72B73.neighbors A72B73.checked

/-! ### `R(B_77, B_78) = 2·(77+78) + 1 = 311` -/
namespace A77B78
def listA : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 20, 21, 22, 23, 25, 28, 33, 35, 38, 41, 42, 44, 45, 46, 49, 53, 55, 56, 57, 61, 65, 66, 67, 71, 73, 75, 76, 79, 80, 82, 84, 88, 89, 90, 94, 98, 99, 100, 102, 106, 109, 110, 111, 113, 114, 117, 120, 122, 127, 130, 132, 133, 134, 135, 139, 141, 146, 147, 148, 149, 150, 151, 152, 153, 154]
def listB : List ℕ := [0, 1, 2, 3, 4, 7, 9, 10, 12, 13, 14, 16, 18, 20, 21, 22, 23, 26, 27, 28, 30, 33, 35, 36, 37, 38, 39, 40, 42, 43, 46, 52, 53, 58, 62, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 80, 83, 87, 92, 93, 94, 95, 98, 101, 105, 108, 109, 110, 114, 118, 119, 122, 123, 125, 127, 129, 130, 131, 136, 137, 139, 142, 145, 147, 150, 152, 153]
def A : ℕ := 45586290883120655240548229613914954315605296126
def B : ℕ := 18783765872208024177439404677901746782864766623
/-- the opposites of `B` -/
def C : ℕ := 43328514359696214061091345765853207013383546157
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 76 ∧ listB.length = 77 := by decide +kernel
theorem symm : ∀ x : ZMod 155, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 155 B = 77 := by decide +kernel
theorem neighbors : NbOk 155 A B C := by decide +kernel
theorem checked : check 155 A B C 77 78 = true := by decide +kernel
end A77B78
theorem ramsey_B77_B78_eq_311 : BookRamsey 77 78 311 :=
  exact_case (m := 155) A77B78.A A77B78.B A77B78.C 77 78 (by norm_num) rfl (Or.inr (Or.inl rfl)) A77B78.symm A77B78.size A77B78.neighbors A77B78.checked

/-! ### `R(B_80, B_81) = 2·(80+81) + 1 = 323` -/
namespace A80B81
def listA : List ℕ := [1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 22, 24, 28, 30, 33, 34, 36, 37, 41, 43, 44, 45, 52, 54, 57, 59, 61, 62, 63, 64, 66, 69, 73, 76, 77, 79, 82, 84, 85, 88, 92, 95, 97, 98, 99, 100, 102, 104, 107, 109, 116, 117, 118, 120, 124, 125, 127, 128, 131, 133, 137, 139, 141, 144, 145, 146, 147, 148, 151, 152, 153, 154, 157, 158, 159, 160]
def listB : List ℕ := [2, 3, 5, 8, 10, 13, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 30, 36, 39, 43, 44, 47, 49, 50, 51, 52, 53, 54, 55, 59, 60, 61, 63, 65, 69, 70, 75, 78, 81, 82, 91, 92, 93, 94, 95, 96, 97, 100, 102, 104, 107, 108, 109, 110, 112, 116, 117, 118, 120, 121, 122, 126, 127, 128, 129, 131, 132, 133, 138, 141, 142, 144, 145, 146, 150, 151, 155, 156, 159, 160]
def A : ℕ := 2783827996781218126643147476000172543330533762974
def B : ℕ := 2333714814360992505782794419394937257568780363052
/-- the opposites of `B` -/
def C : ℕ := 1202177359226215803825060077556008026528454249574
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 80 ∧ listB.length = 80 := by decide +kernel
theorem symm : ∀ x : ZMod 161, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 161 B = 80 := by decide +kernel
theorem neighbors : NbOk 161 A B C := by decide +kernel
theorem checked : check 161 A B C 80 81 = true := by decide +kernel
end A80B81
theorem ramsey_B80_B81_eq_323 : BookRamsey 80 81 323 :=
  exact_case (m := 161) A80B81.A A80B81.B A80B81.C 80 81 (by norm_num) rfl (Or.inr (Or.inl rfl)) A80B81.symm A80B81.size A80B81.neighbors A80B81.checked

/-! ### `R(B_108, B_109) = 2·(108+109) + 1 = 435` -/
namespace A108B109
def listA : List ℕ := [2, 4, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 27, 28, 34, 35, 37, 38, 40, 42, 44, 45, 46, 49, 50, 51, 52, 57, 59, 61, 65, 66, 67, 70, 77, 82, 83, 84, 85, 86, 91, 94, 95, 96, 97, 100, 104, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 122, 123, 126, 131, 132, 133, 134, 135, 140, 147, 150, 151, 152, 156, 158, 160, 165, 166, 167, 168, 171, 172, 173, 175, 177, 179, 180, 182, 183, 189, 190, 193, 196, 197, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 213, 215]
def listB : List ℕ := [1, 2, 3, 6, 7, 8, 9, 11, 12, 14, 16, 18, 20, 22, 25, 28, 30, 31, 35, 37, 40, 45, 46, 47, 48, 49, 50, 52, 54, 57, 58, 59, 61, 62, 64, 65, 66, 69, 70, 72, 75, 79, 80, 81, 83, 84, 85, 88, 90, 92, 93, 95, 99, 103, 106, 110, 111, 112, 115, 116, 118, 122, 123, 124, 126, 127, 129, 130, 131, 132, 133, 134, 136, 137, 139, 140, 143, 145, 146, 147, 148, 150, 152, 153, 155, 159, 165, 167, 170, 171, 172, 173, 175, 177, 178, 183, 186, 187, 188, 191, 196, 200, 202, 203, 205, 206, 212, 215]
def A : ℕ := 72093181178562928097420301036368629045412105054105300827043787732
def B : ℕ := 59413424582029507587238562870029618875154085785947274833904884686
/-- the opposites of `B` -/
def C : ℕ := 190638549859557079838697740337831442355336985972730316231341692964
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 108 ∧ listB.length = 108 := by decide +kernel
theorem symm : ∀ x : ZMod 217, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 217 B = 108 := by decide +kernel
theorem neighbors : NbOk 217 A B C := by decide +kernel
theorem checked : check 217 A B C 108 109 = true := by decide +kernel
end A108B109
theorem ramsey_B108_B109_eq_435 : BookRamsey 108 109 435 :=
  exact_case (m := 217) A108B109.A A108B109.B A108B109.C 108 109 (by norm_num) rfl (Or.inr (Or.inl rfl)) A108B109.symm A108B109.size A108B109.neighbors A108B109.checked

/-! ### `R(B_30, B_32) = 2·(30+32) + 1 = 125` -/
namespace A30B32
def listA : List ℕ := [1, 3, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 19, 28, 29, 33, 34, 43, 44, 45, 47, 48, 50, 51, 52, 53, 55, 56, 59, 61]
def listB : List ℕ := [0, 2, 4, 5, 6, 9, 15, 16, 19, 22, 23, 25, 28, 30, 32, 33, 34, 35, 39, 40, 42, 44, 45, 47, 48, 53, 54, 55, 56, 60]
def A : ℕ := 3007762462868954826
def B : ℕ := 1288510595578561141
/-- the opposites of `B` -/
def C : ℕ := 1666553574661211077
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 30 ∧ listB.length = 30 := by decide +kernel
theorem symm : ∀ x : ZMod 62, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 62 B = 30 := by decide +kernel
theorem neighbors : NbOk 62 A B C := by decide +kernel
theorem checked : check 62 A B C 30 32 = true := by decide +kernel
end A30B32
theorem ramsey_B30_B32_eq_125 : BookRamsey 30 32 125 :=
  exact_case (m := 62) A30B32.A A30B32.B A30B32.C 30 32 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A30B32.symm A30B32.size A30B32.neighbors A30B32.checked

/-! ### `R(B_32, B_34) = 2·(32+34) + 1 = 133` -/
namespace A32B34
def listA : List ℕ := [2, 6, 8, 9, 10, 11, 15, 18, 21, 23, 25, 26, 29, 30, 31, 32, 34, 35, 36, 37, 40, 41, 43, 45, 48, 51, 55, 56, 57, 58, 60, 64]
def listB : List ℕ := [0, 1, 2, 3, 6, 12, 14, 15, 16, 17, 18, 22, 24, 27, 30, 31, 32, 37, 40, 44, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 62]
def A : ℕ := 20142678353253797700
def B : ℕ := 6840705195807592527
/-- the opposites of `B` -/
def C : ℕ := 65743288546233924561
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 32 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 66, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 66 B = 32 := by decide +kernel
theorem neighbors : NbOk 66 A B C := by decide +kernel
theorem checked : check 66 A B C 32 34 = true := by decide +kernel
end A32B34
theorem ramsey_B32_B34_eq_133 : BookRamsey 32 34 133 :=
  exact_case (m := 66) A32B34.A A32B34.B A32B34.C 32 34 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A32B34.symm A32B34.size A32B34.neighbors A32B34.checked

/-! ### `R(B_34, B_36) = 2·(34+36) + 1 = 141` -/
namespace A34B36
def listA : List ℕ := [1, 3, 5, 8, 9, 10, 12, 13, 14, 15, 17, 18, 21, 24, 29, 31, 32, 38, 39, 41, 46, 49, 52, 53, 55, 56, 57, 58, 60, 61, 62, 65, 67, 69]
def listB : List ℕ := [1, 3, 8, 9, 12, 13, 14, 15, 17, 18, 20, 26, 27, 28, 33, 36, 38, 39, 40, 45, 46, 47, 48, 50, 51, 52, 54, 55, 58, 62, 63, 67, 68, 69]
def A : ℕ := 783388280731568895786
def B : ℕ := 1047203410821552468746
/-- the opposites of `B` -/
def C : ℕ := 745342391578622005646
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 34 ∧ listB.length = 34 := by decide +kernel
theorem symm : ∀ x : ZMod 70, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 70 B = 34 := by decide +kernel
theorem neighbors : NbOk 70 A B C := by decide +kernel
theorem checked : check 70 A B C 34 36 = true := by decide +kernel
end A34B36
theorem ramsey_B34_B36_eq_141 : BookRamsey 34 36 141 :=
  exact_case (m := 70) A34B36.A A34B36.B A34B36.C 34 36 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A34B36.symm A34B36.size A34B36.neighbors A34B36.checked

/-! ### `R(B_36, B_38) = 2·(36+38) + 1 = 149` -/
namespace A36B38
def listA : List ℕ := [1, 2, 3, 6, 7, 8, 9, 11, 14, 18, 20, 21, 22, 24, 25, 27, 32, 33, 41, 42, 47, 49, 50, 52, 53, 54, 56, 60, 63, 65, 66, 67, 68, 71, 72, 73]
def listB : List ℕ := [3, 4, 5, 7, 9, 11, 13, 14, 19, 21, 22, 25, 27, 28, 29, 30, 31, 33, 34, 40, 41, 44, 49, 51, 53, 54, 58, 62, 65, 66, 67, 68, 70, 71, 72, 73]
def A : ℕ := 17092166724785431399374
def B : ℕ := 18267206406635258407608
/-- the opposites of `B` -/
def C : ℕ := 4329270628348872168414
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 36 ∧ listB.length = 36 := by decide +kernel
theorem symm : ∀ x : ZMod 74, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 74 B = 36 := by decide +kernel
theorem neighbors : NbOk 74 A B C := by decide +kernel
theorem checked : check 74 A B C 36 38 = true := by decide +kernel
end A36B38
theorem ramsey_B36_B38_eq_149 : BookRamsey 36 38 149 :=
  exact_case (m := 74) A36B38.A A36B38.B A36B38.C 36 38 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A36B38.symm A36B38.size A36B38.neighbors A36B38.checked

/-! ### `R(B_38, B_40) = 2·(38+40) + 1 = 157` -/
namespace A38B40
def listA : List ℕ := [3, 4, 5, 6, 7, 10, 11, 13, 14, 16, 18, 19, 22, 24, 26, 31, 36, 37, 38, 40, 41, 42, 47, 52, 54, 56, 59, 60, 62, 64, 65, 67, 68, 71, 72, 73, 74, 75]
def listB : List ℕ := [0, 1, 5, 11, 14, 15, 22, 23, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 44, 49, 50, 53, 54, 57, 58, 60, 61, 63, 64, 69, 70, 72, 74, 76, 77]
def A : ℕ := 73701178367254513675512
def B : ℕ := 252087900983974732810275
/-- the opposites of `B` -/
def C : ℕ := 160735824376827951366999
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 38 ∧ listB.length = 38 := by decide +kernel
theorem symm : ∀ x : ZMod 78, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 78 B = 38 := by decide +kernel
theorem neighbors : NbOk 78 A B C := by decide +kernel
theorem checked : check 78 A B C 38 40 = true := by decide +kernel
end A38B40
theorem ramsey_B38_B40_eq_157 : BookRamsey 38 40 157 :=
  exact_case (m := 78) A38B40.A A38B40.B A38B40.C 38 40 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A38B40.symm A38B40.size A38B40.neighbors A38B40.checked

/-! ### `R(B_42, B_44) = 2·(42+44) + 1 = 173` -/
namespace A42B44
def listA : List ℕ := [1, 7, 10, 15, 16, 17, 18, 19, 20, 22, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40, 41, 45, 46, 47, 49, 52, 53, 54, 55, 57, 59, 60, 64, 66, 67, 68, 69, 70, 71, 76, 79, 85]
def listB : List ℕ := [5, 7, 8, 9, 11, 13, 14, 18, 19, 22, 23, 26, 29, 30, 35, 37, 39, 40, 42, 45, 46, 48, 50, 51, 52, 54, 55, 63, 64, 66, 68, 70, 71, 73, 74, 75, 76, 77, 80, 81, 84, 85]
def A : ℕ := 39370315969316709659018370
def B : ℕ := 61951941964461486675618720
/-- the opposites of `B` -/
def C : ℕ := 3528079526818939602845286
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 42 ∧ listB.length = 42 := by decide +kernel
theorem symm : ∀ x : ZMod 86, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 86 B = 42 := by decide +kernel
theorem neighbors : NbOk 86 A B C := by decide +kernel
theorem checked : check 86 A B C 42 44 = true := by decide +kernel
end A42B44
theorem ramsey_B42_B44_eq_173 : BookRamsey 42 44 173 :=
  exact_case (m := 86) A42B44.A A42B44.B A42B44.C 42 44 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A42B44.symm A42B44.size A42B44.neighbors A42B44.checked

/-! ### `R(B_44, B_46) = 2·(44+46) + 1 = 181` -/
namespace A44B46
def listA : List ℕ := [2, 4, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 25, 29, 32, 35, 37, 38, 39, 42, 48, 51, 52, 53, 55, 58, 61, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 79, 80, 81, 86, 88]
def listB : List ℕ := [0, 4, 6, 7, 12, 22, 23, 24, 26, 27, 28, 30, 32, 35, 36, 37, 41, 43, 44, 46, 47, 48, 50, 51, 52, 54, 58, 59, 60, 63, 64, 65, 68, 69, 70, 73, 75, 76, 77, 80, 82, 83, 85, 88]
def A : ℕ := 391632827939791195199667732
def B : ℕ := 364162701602980080279097553
/-- the opposites of `B` -/
def C : ℕ := 106688253876636336203687333
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 44 ∧ listB.length = 44 := by decide +kernel
theorem symm : ∀ x : ZMod 90, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 90 B = 44 := by decide +kernel
theorem neighbors : NbOk 90 A B C := by decide +kernel
theorem checked : check 90 A B C 44 46 = true := by decide +kernel
end A44B46
theorem ramsey_B44_B46_eq_181 : BookRamsey 44 46 181 :=
  exact_case (m := 90) A44B46.A A44B46.B A44B46.C 44 46 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A44B46.symm A44B46.size A44B46.neighbors A44B46.checked

/-! ### `R(B_48, B_50) = 2·(48+50) + 1 = 197` -/
namespace A48B50
def listA : List ℕ := [3, 5, 6, 9, 10, 11, 13, 14, 15, 16, 18, 23, 24, 25, 27, 28, 30, 34, 40, 41, 42, 45, 47, 48, 50, 51, 53, 56, 57, 58, 64, 68, 70, 71, 73, 74, 75, 80, 82, 83, 84, 85, 87, 88, 89, 92, 93, 95]
def listB : List ℕ := [1, 2, 6, 10, 12, 13, 17, 20, 21, 23, 27, 29, 32, 33, 35, 36, 37, 38, 45, 47, 48, 53, 55, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 73, 74, 75, 78, 79, 80, 81, 82, 83, 86, 87, 89, 91, 96]
def A : ℕ := 55626373706945456965459242600
def B : ℕ := 82574236560048753180752884806
/-- the opposites of `B` -/
def C : ℕ := 243064701645658100891236932228
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 48 ∧ listB.length = 48 := by decide +kernel
theorem symm : ∀ x : ZMod 98, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 98 B = 48 := by decide +kernel
theorem neighbors : NbOk 98 A B C := by decide +kernel
theorem checked : check 98 A B C 48 50 = true := by decide +kernel
end A48B50
theorem ramsey_B48_B50_eq_197 : BookRamsey 48 50 197 :=
  exact_case (m := 98) A48B50.A A48B50.B A48B50.C 48 50 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A48B50.symm A48B50.size A48B50.neighbors A48B50.checked

/-! ### `R(B_56, B_58) = 2·(56+58) + 1 = 229` -/
namespace A56B58
def listA : List ℕ := [2, 4, 5, 6, 10, 12, 13, 14, 16, 17, 18, 19, 23, 25, 27, 28, 29, 30, 32, 34, 35, 39, 42, 44, 45, 47, 48, 53, 61, 66, 67, 69, 70, 72, 75, 79, 80, 82, 84, 85, 86, 87, 89, 91, 95, 96, 97, 98, 100, 101, 102, 104, 108, 109, 110, 112]
def listB : List ℕ := [1, 2, 3, 7, 11, 12, 13, 14, 18, 21, 22, 23, 25, 27, 32, 33, 39, 40, 44, 45, 46, 47, 48, 49, 52, 57, 60, 61, 65, 67, 69, 72, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 98, 101, 104, 107, 108, 110, 111, 113]
def A : ℕ := 7493680300853803765657104488035444
def B : ℕ := 14788762852791217221266922073782414
/-- the opposites of `B` -/
def C : ℕ := 18354410381052674706097512794629338
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 56 ∧ listB.length = 56 := by decide +kernel
theorem symm : ∀ x : ZMod 114, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 114 B = 56 := by decide +kernel
theorem neighbors : NbOk 114 A B C := by decide +kernel
theorem checked : check 114 A B C 56 58 = true := by decide +kernel
end A56B58
theorem ramsey_B56_B58_eq_229 : BookRamsey 56 58 229 :=
  exact_case (m := 114) A56B58.A A56B58.B A56B58.C 56 58 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A56B58.symm A56B58.size A56B58.neighbors A56B58.checked

/-! ### `R(B_60, B_62) = 2·(60+62) + 1 = 245` -/
namespace A60B62
def listA : List ℕ := [7, 8, 10, 11, 16, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 37, 38, 43, 44, 46, 47, 48, 49, 50, 53, 55, 56, 57, 59, 63, 65, 66, 67, 69, 72, 73, 74, 75, 76, 78, 79, 84, 85, 89, 90, 92, 94, 96, 97, 98, 99, 100, 101, 103, 106, 111, 112, 114, 115]
def listB : List ℕ := [1, 2, 3, 4, 7, 8, 9, 14, 18, 21, 23, 25, 26, 27, 28, 30, 32, 33, 36, 38, 40, 41, 43, 44, 47, 51, 52, 53, 55, 57, 59, 60, 63, 64, 67, 68, 72, 73, 79, 80, 81, 85, 87, 88, 91, 93, 95, 98, 101, 102, 103, 105, 110, 111, 112, 113, 115, 116, 119, 121]
def A : ℕ := 70192296482468234471673102154141056
def B : ℕ := 3467214908627532375292248742514934686
/-- the opposites of `B` -/
def C : ℕ := 5057645414321880828797313857634311882
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 60 ∧ listB.length = 60 := by decide +kernel
theorem symm : ∀ x : ZMod 122, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 122 B = 60 := by decide +kernel
theorem neighbors : NbOk 122 A B C := by decide +kernel
theorem checked : check 122 A B C 60 62 = true := by decide +kernel
end A60B62
theorem ramsey_B60_B62_eq_245 : BookRamsey 60 62 245 :=
  exact_case (m := 122) A60B62.A A60B62.B A60B62.C 60 62 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A60B62.symm A60B62.size A60B62.neighbors A60B62.checked

/-! ### `R(B_66, B_68) = 2·(66+68) + 1 = 269` -/
namespace A66B68
def listA : List ℕ := [1, 2, 3, 5, 6, 7, 9, 10, 11, 20, 22, 23, 24, 26, 29, 31, 32, 37, 39, 40, 44, 46, 47, 49, 50, 51, 53, 58, 59, 60, 63, 64, 65, 69, 70, 71, 74, 75, 76, 81, 83, 84, 85, 87, 88, 90, 94, 95, 97, 102, 103, 105, 108, 110, 111, 112, 114, 123, 124, 125, 127, 128, 129, 131, 132, 133]
def listB : List ℕ := [5, 6, 11, 13, 16, 17, 21, 23, 25, 30, 32, 34, 35, 38, 40, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 60, 62, 63, 66, 68, 73, 76, 77, 79, 82, 83, 85, 86, 88, 89, 91, 92, 93, 96, 97, 99, 100, 101, 104, 105, 107, 108, 109, 110, 112, 115, 119, 121, 122, 123, 124, 129, 131, 132, 133]
def A : ℕ := 20321267835781560377271795399776309087982
def B : ℕ := 19776967965386831486478430298520053557344
/-- the opposites of `B` -/
def C : ℕ := 1034651498352750299176029658386226789422
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 66 ∧ listB.length = 66 := by decide +kernel
theorem symm : ∀ x : ZMod 134, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 134 B = 66 := by decide +kernel
theorem neighbors : NbOk 134 A B C := by decide +kernel
theorem checked : check 134 A B C 66 68 = true := by decide +kernel
end A66B68
theorem ramsey_B66_B68_eq_269 : BookRamsey 66 68 269 :=
  exact_case (m := 134) A66B68.A A66B68.B A66B68.C 66 68 (by norm_num) rfl (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num⟩))) A66B68.symm A66B68.size A66B68.neighbors A66B68.checked

/-! ### `R(B_12, B_15) = 2·(12+15) + 1 = 55` -/
namespace A12B15
def listA : List ℕ := [4, 6, 8, 9, 12, 13, 14, 15, 18, 19, 21, 23]
def listB : List ℕ := [2, 3, 4, 5, 9, 13, 14, 16, 17, 20, 23, 25]
def A : ℕ := 11334480
def B : ℕ := 43213372
/-- the opposites of `B` -/
def C : ℕ := 63204500
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 12 ∧ listB.length = 12 := by decide +kernel
theorem symm : ∀ x : ZMod 27, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 27 B = 12 := by decide +kernel
theorem neighbors : NbOk 27 A B C := by decide +kernel
theorem checked : check 27 A B C 12 15 = true := by decide +kernel
end A12B15
theorem ramsey_B12_B15_eq_55 : BookRamsey 12 15 55 :=
  exact_case (m := 27) A12B15.A A12B15.B A12B15.C 12 15 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A12B15.symm A12B15.size A12B15.neighbors A12B15.checked

/-! ### `R(B_15, B_18) = 2·(15+18) + 1 = 67` -/
namespace A15B18
def listA : List ℕ := [1, 2, 4, 8, 9, 10, 13, 16, 17, 20, 23, 24, 25, 29, 31, 32]
def listB : List ℕ := [0, 1, 3, 5, 9, 11, 12, 14, 22, 26, 27, 28, 29, 31, 32]
def A : ℕ := 7039297302
def B : ℕ := 7453301291
/-- the opposites of `B` -/
def C : ℕ := 5660739831
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 16 ∧ listB.length = 15 := by decide +kernel
theorem symm : ∀ x : ZMod 33, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 33 B = 15 := by decide +kernel
theorem neighbors : NbOk 33 A B C := by decide +kernel
theorem checked : check 33 A B C 15 18 = true := by decide +kernel
end A15B18
theorem ramsey_B15_B18_eq_67 : BookRamsey 15 18 67 :=
  exact_case (m := 33) A15B18.A A15B18.B A15B18.C 15 18 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A15B18.symm A15B18.size A15B18.neighbors A15B18.checked

/-! ### `R(B_16, B_19) = 2·(16+19) + 1 = 71` -/
namespace A16B19
def listA : List ℕ := [2, 3, 9, 11, 12, 13, 14, 16, 19, 21, 22, 23, 24, 26, 32, 33]
def listB : List ℕ := [4, 6, 7, 8, 11, 12, 15, 19, 21, 23, 24, 25, 27, 28, 30, 33]
def A : ℕ := 12984089100
def B : ℕ := 10127710672
/-- the opposites of `B` -/
def C : ℕ := 3113311652
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 16 ∧ listB.length = 16 := by decide +kernel
theorem symm : ∀ x : ZMod 35, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 35 B = 16 := by decide +kernel
theorem neighbors : NbOk 35 A B C := by decide +kernel
theorem checked : check 35 A B C 16 19 = true := by decide +kernel
end A16B19
theorem ramsey_B16_B19_eq_71 : BookRamsey 16 19 71 :=
  exact_case (m := 35) A16B19.A A16B19.B A16B19.C 16 19 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A16B19.symm A16B19.size A16B19.neighbors A16B19.checked

/-! ### `R(B_18, B_21) = 2·(18+21) + 1 = 79` -/
namespace A18B21
def listA : List ℕ := [1, 3, 4, 5, 6, 7, 12, 15, 19, 20, 24, 27, 32, 33, 34, 35, 36, 38]
def listB : List ℕ := [0, 2, 3, 5, 7, 8, 11, 15, 21, 22, 25, 26, 27, 28, 32, 35, 37, 38]
def A : ℕ := 408174498042
def B : ℕ := 451481209261
/-- the opposites of `B` -/
def C : ℕ := 230066387095
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 18 ∧ listB.length = 18 := by decide +kernel
theorem symm : ∀ x : ZMod 39, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 39 B = 18 := by decide +kernel
theorem neighbors : NbOk 39 A B C := by decide +kernel
theorem checked : check 39 A B C 18 21 = true := by decide +kernel
end A18B21
theorem ramsey_B18_B21_eq_79 : BookRamsey 18 21 79 :=
  exact_case (m := 39) A18B21.A A18B21.B A18B21.C 18 21 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A18B21.symm A18B21.size A18B21.neighbors A18B21.checked

/-! ### `R(B_20, B_23) = 2·(20+23) + 1 = 87` -/
namespace A20B23
def listA : List ℕ := [4, 7, 8, 10, 12, 14, 15, 19, 20, 21, 22, 23, 24, 28, 29, 31, 33, 35, 36, 39]
def listB : List ℕ := [3, 4, 5, 9, 11, 12, 14, 16, 17, 18, 22, 26, 29, 32, 35, 36, 37, 38, 39, 42]
def A : ℕ := 664410838416
def B : ℕ := 5468102023736
/-- the opposites of `B` -/
def C : ℕ := 1948541667826
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 20 ∧ listB.length = 20 := by decide +kernel
theorem symm : ∀ x : ZMod 43, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 43 B = 20 := by decide +kernel
theorem neighbors : NbOk 43 A B C := by decide +kernel
theorem checked : check 43 A B C 20 23 = true := by decide +kernel
end A20B23
theorem ramsey_B20_B23_eq_87 : BookRamsey 20 23 87 :=
  exact_case (m := 43) A20B23.A A20B23.B A20B23.C 20 23 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A20B23.symm A20B23.size A20B23.neighbors A20B23.checked

/-! ### `R(B_21, B_24) = 2·(21+24) + 1 = 91` -/
namespace A21B24
def listA : List ℕ := [1, 2, 5, 6, 7, 9, 12, 14, 18, 21, 22, 23, 24, 27, 31, 33, 36, 38, 39, 40, 43, 44]
def listB : List ℕ := [0, 1, 4, 5, 9, 11, 12, 14, 15, 17, 19, 20, 23, 25, 32, 33, 34, 40, 42, 43, 44]
def A : ℕ := 28392047268582
def B : ℕ := 31915945679411
/-- the opposites of `B` -/
def C : ℕ := 20988805789743
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 22 ∧ listB.length = 21 := by decide +kernel
theorem symm : ∀ x : ZMod 45, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 45 B = 21 := by decide +kernel
theorem neighbors : NbOk 45 A B C := by decide +kernel
theorem checked : check 45 A B C 21 24 = true := by decide +kernel
end A21B24
theorem ramsey_B21_B24_eq_91 : BookRamsey 21 24 91 :=
  exact_case (m := 45) A21B24.A A21B24.B A21B24.C 21 24 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A21B24.symm A21B24.size A21B24.neighbors A21B24.checked

/-! ### `R(B_22, B_25) = 2·(22+25) + 1 = 95` -/
namespace A22B25
def listA : List ℕ := [1, 3, 6, 9, 10, 13, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 34, 37, 38, 41, 44, 46]
def listB : List ℕ := [0, 1, 4, 6, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 27, 28, 30, 34, 38, 39, 45, 46]
def A : ℕ := 90590485947978
def B : ℕ := 106396453400659
/-- the opposites of `B` -/
def C : ℕ := 81428072768263
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 22 ∧ listB.length = 22 := by decide +kernel
theorem symm : ∀ x : ZMod 47, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 47 B = 22 := by decide +kernel
theorem neighbors : NbOk 47 A B C := by decide +kernel
theorem checked : check 47 A B C 22 25 = true := by decide +kernel
end A22B25
theorem ramsey_B22_B25_eq_95 : BookRamsey 22 25 95 :=
  exact_case (m := 47) A22B25.A A22B25.B A22B25.C 22 25 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A22B25.symm A22B25.size A22B25.neighbors A22B25.checked

/-! ### `R(B_24, B_27) = 2·(24+27) + 1 = 103` -/
namespace A24B27
def listA : List ℕ := [1, 2, 3, 4, 6, 8, 12, 13, 16, 19, 24, 25, 26, 27, 32, 35, 38, 39, 43, 45, 47, 48, 49, 50]
def listB : List ℕ := [6, 8, 11, 12, 14, 15, 16, 18, 21, 24, 29, 30, 31, 32, 33, 37, 38, 40, 42, 44, 45, 46, 48, 49]
def A : ℕ := 2155906331128158
def B : ℕ := 973496769698112
/-- the opposites of `B` -/
def C : ℕ := 45880056769260
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 24 ∧ listB.length = 24 := by decide +kernel
theorem symm : ∀ x : ZMod 51, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 51 B = 24 := by decide +kernel
theorem neighbors : NbOk 51 A B C := by decide +kernel
theorem checked : check 51 A B C 24 27 = true := by decide +kernel
end A24B27
theorem ramsey_B24_B27_eq_103 : BookRamsey 24 27 103 :=
  exact_case (m := 51) A24B27.A A24B27.B A24B27.C 24 27 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A24B27.symm A24B27.size A24B27.neighbors A24B27.checked

/-! ### `R(B_25, B_28) = 2·(25+28) + 1 = 107` -/
namespace A25B28
def listA : List ℕ := [3, 5, 7, 9, 10, 12, 13, 14, 19, 20, 22, 23, 25, 28, 30, 31, 33, 34, 39, 40, 41, 43, 44, 46, 48, 50]
def listB : List ℕ := [1, 2, 4, 5, 6, 7, 8, 13, 15, 19, 20, 27, 28, 31, 32, 33, 36, 37, 44, 46, 47, 48, 50, 51, 52]
def A : ℕ := 1508009504700072
def B : ℕ := 8391694338269686
/-- the opposites of `B` -/
def C : ℕ := 7847515243348718
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 26 ∧ listB.length = 25 := by decide +kernel
theorem symm : ∀ x : ZMod 53, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 53 B = 25 := by decide +kernel
theorem neighbors : NbOk 53 A B C := by decide +kernel
theorem checked : check 53 A B C 25 28 = true := by decide +kernel
end A25B28
theorem ramsey_B25_B28_eq_107 : BookRamsey 25 28 107 :=
  exact_case (m := 53) A25B28.A A25B28.B A25B28.C 25 28 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A25B28.symm A25B28.size A25B28.neighbors A25B28.checked

/-! ### `R(B_26, B_29) = 2·(26+29) + 1 = 111` -/
namespace A26B29
def listA : List ℕ := [2, 4, 6, 7, 8, 9, 12, 18, 19, 21, 25, 26, 27, 28, 29, 30, 34, 36, 37, 43, 46, 47, 48, 49, 51, 53]
def listB : List ℕ := [0, 1, 2, 5, 6, 7, 9, 12, 13, 14, 16, 18, 21, 26, 31, 35, 38, 39, 41, 42, 44, 45, 47, 48, 49, 53]
def A : ℕ := 12323551779230676
def B : ℕ := 10052596511634151
/-- the opposites of `B` -/
def C : ℕ := 29078389437722053
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 26 ∧ listB.length = 26 := by decide +kernel
theorem symm : ∀ x : ZMod 55, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 55 B = 26 := by decide +kernel
theorem neighbors : NbOk 55 A B C := by decide +kernel
theorem checked : check 55 A B C 26 29 = true := by decide +kernel
end A26B29
theorem ramsey_B26_B29_eq_111 : BookRamsey 26 29 111 :=
  exact_case (m := 55) A26B29.A A26B29.B A26B29.C 26 29 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A26B29.symm A26B29.size A26B29.neighbors A26B29.checked

/-! ### `R(B_27, B_30) = 2·(27+30) + 1 = 115` -/
namespace A27B30
def listA : List ℕ := [3, 5, 6, 7, 13, 15, 16, 19, 20, 21, 22, 24, 26, 27, 30, 31, 33, 35, 36, 37, 38, 41, 42, 44, 50, 51, 52, 54]
def listB : List ℕ := [2, 4, 6, 7, 9, 11, 13, 14, 15, 18, 19, 21, 22, 23, 25, 28, 33, 34, 36, 37, 38, 39, 41, 42, 46, 53, 54]
def A : ℕ := 25920414546501864
def B : ℕ := 27099620457638612
/-- the opposites of `B` -/
def C : ℕ := 48797275794540568
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 28 ∧ listB.length = 27 := by decide +kernel
theorem symm : ∀ x : ZMod 57, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 57 B = 27 := by decide +kernel
theorem neighbors : NbOk 57 A B C := by decide +kernel
theorem checked : check 57 A B C 27 30 = true := by decide +kernel
end A27B30
theorem ramsey_B27_B30_eq_115 : BookRamsey 27 30 115 :=
  exact_case (m := 57) A27B30.A A27B30.B A27B30.C 27 30 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A27B30.symm A27B30.size A27B30.neighbors A27B30.checked

/-! ### `R(B_28, B_31) = 2·(28+31) + 1 = 119` -/
namespace A28B31
def listA : List ℕ := [2, 4, 6, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 29, 30, 33, 35, 38, 39, 40, 42, 43, 44, 45, 46, 53, 55, 57]
def listB : List ℕ := [1, 2, 3, 5, 8, 9, 11, 13, 14, 15, 18, 19, 22, 26, 29, 34, 38, 39, 40, 41, 43, 46, 48, 49, 54, 55, 56, 57]
def A : ℕ := 189289492584849492
def B : ℕ := 271143708367055662
/-- the opposites of `B` -/
def C : ℕ := 526203322449603644
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 28 ∧ listB.length = 28 := by decide +kernel
theorem symm : ∀ x : ZMod 59, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 59 B = 28 := by decide +kernel
theorem neighbors : NbOk 59 A B C := by decide +kernel
theorem checked : check 59 A B C 28 31 = true := by decide +kernel
end A28B31
theorem ramsey_B28_B31_eq_119 : BookRamsey 28 31 119 :=
  exact_case (m := 59) A28B31.A A28B31.B A28B31.C 28 31 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A28B31.symm A28B31.size A28B31.neighbors A28B31.checked

/-! ### `R(B_29, B_32) = 2·(29+32) + 1 = 123` -/
namespace A29B32
def listA : List ℕ := [5, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 25, 26, 28, 30, 31, 33, 35, 36, 41, 42, 43, 44, 47, 48, 50, 51, 52, 54, 56]
def listB : List ℕ := [0, 1, 3, 4, 5, 8, 12, 13, 16, 18, 21, 28, 30, 32, 33, 34, 40, 41, 43, 44, 45, 47, 48, 50, 51, 53, 54, 55, 60]
def A : ℕ := 98408604970675872
def B : ℕ := 1219836714171052347
/-- the opposites of `B` -/
def C : ℕ := 1667221378714529219
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 30 ∧ listB.length = 29 := by decide +kernel
theorem symm : ∀ x : ZMod 61, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 61 B = 29 := by decide +kernel
theorem neighbors : NbOk 61 A B C := by decide +kernel
theorem checked : check 61 A B C 29 32 = true := by decide +kernel
end A29B32
theorem ramsey_B29_B32_eq_123 : BookRamsey 29 32 123 :=
  exact_case (m := 61) A29B32.A A29B32.B A29B32.C 29 32 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A29B32.symm A29B32.size A29B32.neighbors A29B32.checked

/-! ### `R(B_30, B_33) = 2·(30+33) + 1 = 127` -/
namespace A30B33
def listA : List ℕ := [1, 3, 4, 6, 7, 10, 12, 14, 15, 16, 23, 24, 28, 29, 30, 33, 34, 35, 39, 40, 47, 48, 49, 51, 53, 56, 57, 59, 60, 62]
def listB : List ℕ := [1, 2, 4, 5, 6, 8, 9, 10, 13, 16, 17, 18, 19, 20, 24, 30, 31, 32, 33, 34, 36, 39, 40, 47, 52, 55, 57, 59, 61, 62]
def A : ℕ := 6569486930239673562
def B : ℕ := 7678779853446784886
/-- the opposites of `B` -/
def C : ℕ := 7990784884304054614
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 30 ∧ listB.length = 30 := by decide +kernel
theorem symm : ∀ x : ZMod 63, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 63 B = 30 := by decide +kernel
theorem neighbors : NbOk 63 A B C := by decide +kernel
theorem checked : check 63 A B C 30 33 = true := by decide +kernel
end A30B33
theorem ramsey_B30_B33_eq_127 : BookRamsey 30 33 127 :=
  exact_case (m := 63) A30B33.A A30B33.B A30B33.C 30 33 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A30B33.symm A30B33.size A30B33.neighbors A30B33.checked

/-! ### `R(B_31, B_34) = 2·(31+34) + 1 = 131` -/
namespace A31B34
def listA : List ℕ := [1, 2, 3, 4, 8, 9, 10, 12, 14, 16, 17, 25, 26, 29, 30, 32, 33, 35, 36, 39, 40, 48, 49, 51, 53, 55, 56, 57, 61, 62, 63, 64]
def listB : List ℕ := [1, 4, 5, 7, 8, 12, 13, 15, 16, 17, 18, 22, 26, 27, 28, 33, 35, 37, 39, 40, 42, 45, 47, 49, 52, 55, 58, 61, 62, 63, 64]
def A : ℕ := 34851951908279768862
def B : ℕ := 34917153010994360754
/-- the opposites of `B` -/
def C : ℕ := 22353485776878380190
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 32 ∧ listB.length = 31 := by decide +kernel
theorem symm : ∀ x : ZMod 65, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 65 B = 31 := by decide +kernel
theorem neighbors : NbOk 65 A B C := by decide +kernel
theorem checked : check 65 A B C 31 34 = true := by decide +kernel
end A31B34
theorem ramsey_B31_B34_eq_131 : BookRamsey 31 34 131 :=
  exact_case (m := 65) A31B34.A A31B34.B A31B34.C 31 34 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A31B34.symm A31B34.size A31B34.neighbors A31B34.checked

/-! ### `R(B_32, B_35) = 2·(32+35) + 1 = 135` -/
namespace A32B35
def listA : List ℕ := [2, 3, 4, 12, 15, 16, 18, 20, 21, 22, 23, 24, 26, 29, 31, 33, 34, 36, 38, 41, 43, 44, 45, 46, 47, 49, 51, 52, 55, 63, 64, 65]
def listB : List ℕ := [6, 8, 9, 10, 11, 14, 15, 19, 20, 21, 23, 26, 27, 30, 31, 35, 37, 39, 41, 42, 44, 45, 48, 49, 50, 51, 52, 54, 58, 61, 64, 65]
def A : ℕ := 64607226654455336988
def B : ℕ := 57961105827898642240
/-- the opposites of `B` -/
def C : ℕ := 3400731402504741452
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 32 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 67, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 67 B = 32 := by decide +kernel
theorem neighbors : NbOk 67 A B C := by decide +kernel
theorem checked : check 67 A B C 32 35 = true := by decide +kernel
end A32B35
theorem ramsey_B32_B35_eq_135 : BookRamsey 32 35 135 :=
  exact_case (m := 67) A32B35.A A32B35.B A32B35.C 32 35 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A32B35.symm A32B35.size A32B35.neighbors A32B35.checked

/-! ### `R(B_33, B_36) = 2·(33+36) + 1 = 139` -/
namespace A33B36
def listA : List ℕ := [3, 4, 6, 7, 10, 12, 13, 15, 16, 17, 18, 20, 25, 27, 31, 32, 33, 36, 37, 38, 42, 44, 49, 51, 52, 53, 54, 56, 57, 59, 62, 63, 65, 66]
def listB : List ℕ := [4, 6, 7, 10, 11, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 34, 41, 43, 44, 45, 46, 50, 53, 57, 58, 59, 61, 67, 68]
def A : ℕ := 125342518465585984728
def B : ℕ := 446046774357833256144
/-- the opposites of `B` -/
def C : ℕ := 51628065083915574534
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 34 ∧ listB.length = 33 := by decide +kernel
theorem symm : ∀ x : ZMod 69, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 69 B = 33 := by decide +kernel
theorem neighbors : NbOk 69 A B C := by decide +kernel
theorem checked : check 69 A B C 33 36 = true := by decide +kernel
end A33B36
theorem ramsey_B33_B36_eq_139 : BookRamsey 33 36 139 :=
  exact_case (m := 69) A33B36.A A33B36.B A33B36.C 33 36 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A33B36.symm A33B36.size A33B36.neighbors A33B36.checked

/-! ### `R(B_35, B_38) = 2·(35+38) + 1 = 147` -/
namespace A35B38
def listA : List ℕ := [1, 3, 4, 6, 8, 16, 17, 20, 21, 23, 26, 27, 28, 29, 31, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 50, 52, 53, 56, 57, 65, 67, 69, 70, 72]
def listB : List ℕ := [1, 2, 7, 8, 11, 14, 15, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 36, 38, 39, 42, 47, 48, 49, 50, 51, 54, 58, 63, 64, 65, 67, 69, 70]
def A : ℕ := 6677952433530095206746
def B : ℕ := 1983335600875461724550
/-- the opposites of `B` -/
def C : ℕ := 7199720000467688261464
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 36 ∧ listB.length = 35 := by decide +kernel
theorem symm : ∀ x : ZMod 73, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 73 B = 35 := by decide +kernel
theorem neighbors : NbOk 73 A B C := by decide +kernel
theorem checked : check 73 A B C 35 38 = true := by decide +kernel
end A35B38
theorem ramsey_B35_B38_eq_147 : BookRamsey 35 38 147 :=
  exact_case (m := 73) A35B38.A A35B38.B A35B38.C 35 38 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A35B38.symm A35B38.size A35B38.neighbors A35B38.checked

/-! ### `R(B_36, B_39) = 2·(36+39) + 1 = 151` -/
namespace A36B39
def listA : List ℕ := [5, 6, 7, 9, 11, 12, 14, 15, 19, 20, 21, 22, 24, 28, 31, 32, 33, 36, 39, 42, 43, 44, 47, 51, 53, 54, 55, 56, 60, 61, 63, 64, 66, 68, 69, 70]
def listB : List ℕ := [0, 5, 7, 10, 12, 13, 14, 18, 19, 20, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36, 38, 42, 44, 48, 50, 51, 53, 54, 55, 56, 59, 64, 66, 70, 73]
def A : ℕ := 2171088725120942398176
def B : ℕ := 10718273557141936436385
/-- the opposites of `B` -/
def C : ℕ := 1529034454982609930789
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 36 ∧ listB.length = 36 := by decide +kernel
theorem symm : ∀ x : ZMod 75, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 75 B = 36 := by decide +kernel
theorem neighbors : NbOk 75 A B C := by decide +kernel
theorem checked : check 75 A B C 36 39 = true := by decide +kernel
end A36B39
theorem ramsey_B36_B39_eq_151 : BookRamsey 36 39 151 :=
  exact_case (m := 75) A36B39.A A36B39.B A36B39.C 36 39 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A36B39.symm A36B39.size A36B39.neighbors A36B39.checked

/-! ### `R(B_37, B_40) = 2·(37+40) + 1 = 155` -/
namespace A37B40
def listA : List ℕ := [2, 3, 5, 7, 8, 12, 14, 18, 20, 21, 26, 27, 28, 29, 30, 31, 32, 34, 38, 39, 43, 45, 46, 47, 48, 49, 50, 51, 56, 57, 59, 63, 65, 69, 70, 72, 74, 75]
def listB : List ℕ := [0, 1, 4, 7, 8, 11, 12, 13, 15, 16, 20, 22, 23, 24, 25, 28, 30, 31, 34, 36, 37, 39, 40, 44, 45, 50, 58, 60, 62, 67, 68, 70, 71, 72, 73, 74, 75]
def A : ℕ := 63208565680161883967916
def B : ℕ := 74826047981417751755155
/-- the opposites of `B` -/
def C : ℕ := 86909741316031975687933
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 38 ∧ listB.length = 37 := by decide +kernel
theorem symm : ∀ x : ZMod 77, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 77 B = 37 := by decide +kernel
theorem neighbors : NbOk 77 A B C := by decide +kernel
theorem checked : check 77 A B C 37 40 = true := by decide +kernel
end A37B40
theorem ramsey_B37_B40_eq_155 : BookRamsey 37 40 155 :=
  exact_case (m := 77) A37B40.A A37B40.B A37B40.C 37 40 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A37B40.symm A37B40.size A37B40.neighbors A37B40.checked

/-! ### `R(B_38, B_41) = 2·(38+41) + 1 = 159` -/
namespace A38B41
def listA : List ℕ := [6, 8, 9, 11, 12, 14, 15, 18, 20, 22, 24, 25, 29, 30, 33, 34, 35, 36, 37, 42, 43, 44, 45, 46, 49, 50, 54, 55, 57, 59, 61, 64, 65, 67, 68, 70, 71, 73]
def listB : List ℕ := [2, 3, 4, 5, 6, 8, 9, 13, 15, 16, 20, 21, 23, 30, 32, 34, 35, 38, 40, 43, 45, 46, 47, 48, 49, 53, 54, 55, 56, 59, 63, 65, 67, 68, 69, 72, 76, 77]
def A : ℕ := 13487652205484060236608
def B : ℕ := 232475804858608686048124
/-- the opposites of `B` -/
def C : ℕ := 296430891400513044176012
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 38 ∧ listB.length = 38 := by decide +kernel
theorem symm : ∀ x : ZMod 79, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 79 B = 38 := by decide +kernel
theorem neighbors : NbOk 79 A B C := by decide +kernel
theorem checked : check 79 A B C 38 41 = true := by decide +kernel
end A38B41
theorem ramsey_B38_B41_eq_159 : BookRamsey 38 41 159 :=
  exact_case (m := 79) A38B41.A A38B41.B A38B41.C 38 41 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A38B41.symm A38B41.size A38B41.neighbors A38B41.checked

/-! ### `R(B_40, B_43) = 2·(40+43) + 1 = 167` -/
namespace A40B43
def listA : List ℕ := [3, 4, 6, 7, 8, 10, 13, 15, 19, 23, 25, 28, 31, 32, 33, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 50, 51, 52, 55, 58, 60, 64, 68, 70, 73, 75, 76, 77, 79, 80]
def listB : List ℕ := [4, 6, 7, 9, 11, 12, 13, 14, 20, 21, 22, 23, 26, 27, 31, 35, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 54, 56, 57, 59, 64, 65, 66, 68, 69, 70, 72, 76, 80]
def A : ℕ := 2088781657035155314353624
def B : ℕ := 1291402025122131315030736
/-- the opposites of `B` -/
def C : ℕ := 858897918973212269406344
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 40 ∧ listB.length = 40 := by decide +kernel
theorem symm : ∀ x : ZMod 83, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 83 B = 40 := by decide +kernel
theorem neighbors : NbOk 83 A B C := by decide +kernel
theorem checked : check 83 A B C 40 43 = true := by decide +kernel
end A40B43
theorem ramsey_B40_B43_eq_167 : BookRamsey 40 43 167 :=
  exact_case (m := 83) A40B43.A A40B43.B A40B43.C 40 43 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A40B43.symm A40B43.size A40B43.neighbors A40B43.checked

/-! ### `R(B_41, B_44) = 2·(41+44) + 1 = 171` -/
namespace A41B44
def listA : List ℕ := [2, 6, 8, 10, 11, 13, 14, 15, 18, 24, 25, 29, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 53, 54, 56, 60, 61, 67, 70, 71, 72, 74, 75, 77, 79, 83]
def listB : List ℕ := [0, 2, 5, 8, 10, 14, 17, 20, 21, 29, 30, 31, 32, 34, 35, 37, 39, 40, 43, 45, 46, 50, 51, 54, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 73, 75, 78, 80, 81, 82, 84]
def A : ℕ := 10492068872148561892273476
def B : ℕ := 28158046888312249372525861
/-- the opposites of `B` -/
def C : ℕ := 11071938846104103347770555
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 42 ∧ listB.length = 41 := by decide +kernel
theorem symm : ∀ x : ZMod 85, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 85 B = 41 := by decide +kernel
theorem neighbors : NbOk 85 A B C := by decide +kernel
theorem checked : check 85 A B C 41 44 = true := by decide +kernel
end A41B44
theorem ramsey_B41_B44_eq_171 : BookRamsey 41 44 171 :=
  exact_case (m := 85) A41B44.A A41B44.B A41B44.C 41 44 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A41B44.symm A41B44.size A41B44.neighbors A41B44.checked

/-! ### `R(B_42, B_45) = 2·(42+45) + 1 = 175` -/
namespace A42B45
def listA : List ℕ := [1, 3, 6, 7, 8, 10, 11, 17, 18, 19, 20, 23, 24, 25, 29, 32, 35, 39, 40, 42, 43, 44, 45, 47, 48, 52, 55, 58, 62, 63, 64, 67, 68, 69, 70, 76, 77, 79, 80, 81, 84, 86]
def listB : List ℕ := [0, 1, 7, 9, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 28, 30, 32, 33, 34, 40, 43, 44, 45, 46, 48, 49, 52, 53, 54, 55, 56, 57, 60, 63, 64, 67, 69, 74, 77, 83, 85]
def A : ℕ := 101174225749342897676619210
def B : ℕ := 48527804955473311652373123
/-- the opposites of `B` -/
def C : ℕ := 78919808981421940991599637
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 42 ∧ listB.length = 42 := by decide +kernel
theorem symm : ∀ x : ZMod 87, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 87 B = 42 := by decide +kernel
theorem neighbors : NbOk 87 A B C := by decide +kernel
theorem checked : check 87 A B C 42 45 = true := by decide +kernel
end A42B45
theorem ramsey_B42_B45_eq_175 : BookRamsey 42 45 175 :=
  exact_case (m := 87) A42B45.A A42B45.B A42B45.C 42 45 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide +kernel⟩)))) A42B45.symm A42B45.size A42B45.neighbors A42B45.checked

/-! ### `R(B_8, B_12) = 2·(8+12) + 1 = 41` -/
namespace A8B12
def listA : List ℕ := [1, 2, 3, 7, 10, 13, 17, 18, 19]
def listB : List ℕ := [3, 5, 10, 11, 12, 14, 15, 17]
def A : ℕ := 926862
def B : ℕ := 187432
/-- the opposites of `B` -/
def C : ℕ := 165736
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 9 ∧ listB.length = 8 := by decide +kernel
theorem symm : ∀ x : ZMod 20, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 20 B = 8 := by decide +kernel
theorem neighbors : NbOk 20 A B C := by decide +kernel
theorem checked : check 20 A B C 8 12 = true := by decide +kernel
end A8B12
theorem ramsey_B8_B12_eq_41 : BookRamsey 8 12 41 :=
  exact_case (m := 20) A8B12.A A8B12.B A8B12.C 8 12 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A8B12.symm A8B12.size A8B12.neighbors A8B12.checked

/-! ### `R(B_10, B_14) = 2·(10+14) + 1 = 49` -/
namespace A10B14
def listA : List ℕ := [1, 4, 6, 7, 8, 12, 16, 17, 18, 20, 23]
def listB : List ℕ := [2, 5, 11, 12, 14, 15, 16, 18, 19, 20]
def A : ℕ := 9900498
def B : ℕ := 1955876
/-- the opposites of `B` -/
def C : ℕ := 4732784
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 11 ∧ listB.length = 10 := by decide +kernel
theorem symm : ∀ x : ZMod 24, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 24 B = 10 := by decide +kernel
theorem neighbors : NbOk 24 A B C := by decide +kernel
theorem checked : check 24 A B C 10 14 = true := by decide +kernel
end A10B14
theorem ramsey_B10_B14_eq_49 : BookRamsey 10 14 49 :=
  exact_case (m := 24) A10B14.A A10B14.B A10B14.C 10 14 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A10B14.symm A10B14.size A10B14.neighbors A10B14.checked

/-! ### `R(B_12, B_16) = 2·(12+16) + 1 = 57` -/
namespace A12B16
def listA : List ℕ := [2, 3, 7, 10, 12, 13, 14, 15, 16, 18, 21, 25, 26]
def listB : List ℕ := [1, 3, 4, 5, 9, 10, 12, 13, 15, 16, 23, 25]
def A : ℕ := 103150732
def B : ℕ := 42055226
/-- the opposites of `B` -/
def C : ℕ := 193835048
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 13 ∧ listB.length = 12 := by decide +kernel
theorem symm : ∀ x : ZMod 28, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 28 B = 12 := by decide +kernel
theorem neighbors : NbOk 28 A B C := by decide +kernel
theorem checked : check 28 A B C 12 16 = true := by decide +kernel
end A12B16
theorem ramsey_B12_B16_eq_57 : BookRamsey 12 16 57 :=
  exact_case (m := 28) A12B16.A A12B16.B A12B16.C 12 16 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A12B16.symm A12B16.size A12B16.neighbors A12B16.checked

/-! ### `R(B_14, B_18) = 2·(14+18) + 1 = 65` -/
namespace A14B18
def listA : List ℕ := [2, 4, 9, 10, 11, 13, 14, 16, 18, 19, 21, 22, 23, 28, 30]
def listB : List ℕ := [2, 3, 4, 7, 9, 10, 12, 13, 17, 20, 23, 24, 25, 26]
def A : ℕ := 1357737492
def B : ℕ := 127022748
/-- the opposites of `B` -/
def C : ℕ := 1926796224
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 15 ∧ listB.length = 14 := by decide +kernel
theorem symm : ∀ x : ZMod 32, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 32 B = 14 := by decide +kernel
theorem neighbors : NbOk 32 A B C := by decide +kernel
theorem checked : check 32 A B C 14 18 = true := by decide +kernel
end A14B18
theorem ramsey_B14_B18_eq_65 : BookRamsey 14 18 65 :=
  exact_case (m := 32) A14B18.A A14B18.B A14B18.C 14 18 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A14B18.symm A14B18.size A14B18.neighbors A14B18.checked

/-! ### `R(B_16, B_20) = 2·(16+20) + 1 = 73` -/
namespace A16B20
def listA : List ℕ := [2, 5, 6, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 30, 31, 34]
def listB : List ℕ := [3, 4, 5, 6, 13, 14, 17, 18, 20, 22, 23, 26, 27, 29, 32, 34]
def A : ℕ := 20447209572
def B : ℕ := 22227083384
/-- the opposites of `B` -/
def C : ℕ := 16119588500
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 17 ∧ listB.length = 16 := by decide +kernel
theorem symm : ∀ x : ZMod 36, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 36 B = 16 := by decide +kernel
theorem neighbors : NbOk 36 A B C := by decide +kernel
theorem checked : check 36 A B C 16 20 = true := by decide +kernel
end A16B20
theorem ramsey_B16_B20_eq_73 : BookRamsey 16 20 73 :=
  exact_case (m := 36) A16B20.A A16B20.B A16B20.C 16 20 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A16B20.symm A16B20.size A16B20.neighbors A16B20.checked

/-! ### `R(B_18, B_22) = 2·(18+22) + 1 = 81` -/
namespace A18B22
def listA : List ℕ := [3, 7, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 26, 27, 28, 30, 31, 33, 37]
def listB : List ℕ := [3, 7, 8, 10, 11, 12, 15, 17, 19, 22, 25, 30, 33, 35, 36, 37, 38, 39]
def A : ℕ := 149728032392
def B : ℕ := 1074854010248
/-- the opposites of `B` -/
def C : ℕ := 152247239870
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 19 ∧ listB.length = 18 := by decide +kernel
theorem symm : ∀ x : ZMod 40, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 40 B = 18 := by decide +kernel
theorem neighbors : NbOk 40 A B C := by decide +kernel
theorem checked : check 40 A B C 18 22 = true := by decide +kernel
end A18B22
theorem ramsey_B18_B22_eq_81 : BookRamsey 18 22 81 :=
  exact_case (m := 40) A18B22.A A18B22.B A18B22.C 18 22 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A18B22.symm A18B22.size A18B22.neighbors A18B22.checked

/-! ### `R(B_20, B_24) = 2·(20+24) + 1 = 89` -/
namespace A20B24
def listA : List ℕ := [2, 6, 7, 9, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 35, 37, 38, 42]
def listB : List ℕ := [2, 7, 10, 12, 14, 18, 19, 21, 22, 25, 30, 31, 32, 33, 36, 37, 38, 39, 41, 42]
def A : ℕ := 4851769062084
def B : ℕ := 7644008699012
/-- the opposites of `B` -/
def C : ℕ := 4558147844588
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 21 ∧ listB.length = 20 := by decide +kernel
theorem symm : ∀ x : ZMod 44, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 44 B = 20 := by decide +kernel
theorem neighbors : NbOk 44 A B C := by decide +kernel
theorem checked : check 44 A B C 20 24 = true := by decide +kernel
end A20B24
theorem ramsey_B20_B24_eq_89 : BookRamsey 20 24 89 :=
  exact_case (m := 44) A20B24.A A20B24.B A20B24.C 20 24 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A20B24.symm A20B24.size A20B24.neighbors A20B24.checked

/-! ### `R(B_22, B_26) = 2·(22+26) + 1 = 97` -/
namespace A22B26
def listA : List ℕ := [2, 3, 4, 7, 8, 11, 13, 15, 20, 21, 23, 24, 25, 27, 28, 33, 35, 37, 40, 41, 44, 45, 46]
def listB : List ℕ := [3, 6, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 29, 32, 34, 35, 36, 38, 43, 45]
def A : ℕ := 126624690383260
def B : ℕ := 44380466702920
/-- the opposites of `B` -/
def C : ℕ := 40336706073640
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 23 ∧ listB.length = 22 := by decide +kernel
theorem symm : ∀ x : ZMod 48, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 48 B = 22 := by decide +kernel
theorem neighbors : NbOk 48 A B C := by decide +kernel
theorem checked : check 48 A B C 22 26 = true := by decide +kernel
end A22B26
theorem ramsey_B22_B26_eq_97 : BookRamsey 22 26 97 :=
  exact_case (m := 48) A22B26.A A22B26.B A22B26.C 22 26 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A22B26.symm A22B26.size A22B26.neighbors A22B26.checked

/-! ### `R(B_24, B_28) = 2·(24+28) + 1 = 105` -/
namespace A24B28
def listA : List ℕ := [1, 6, 7, 8, 9, 10, 11, 14, 16, 19, 20, 22, 26, 30, 32, 33, 36, 38, 41, 42, 43, 44, 45, 46, 51]
def listB : List ℕ := [0, 2, 4, 7, 8, 14, 21, 22, 25, 26, 27, 30, 31, 32, 36, 38, 39, 40, 42, 43, 45, 47, 50, 51]
def A : ℕ := 2390695907774402
def B : ℕ := 3568816342712725
/-- the opposites of `B` -/
def C : ℕ := 1460429783135911
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 25 ∧ listB.length = 24 := by decide +kernel
theorem symm : ∀ x : ZMod 52, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 52 B = 24 := by decide +kernel
theorem neighbors : NbOk 52 A B C := by decide +kernel
theorem checked : check 52 A B C 24 28 = true := by decide +kernel
end A24B28
theorem ramsey_B24_B28_eq_105 : BookRamsey 24 28 105 :=
  exact_case (m := 52) A24B28.A A24B28.B A24B28.C 24 28 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A24B28.symm A24B28.size A24B28.neighbors A24B28.checked

/-! ### `R(B_26, B_30) = 2·(26+30) + 1 = 113` -/
namespace A26B30
def listA : List ℕ := [3, 4, 5, 6, 9, 10, 12, 14, 15, 17, 21, 25, 27, 28, 29, 31, 35, 39, 41, 42, 44, 46, 47, 50, 51, 52, 53]
def listB : List ℕ := [0, 1, 2, 3, 4, 6, 7, 8, 13, 18, 20, 21, 23, 29, 30, 33, 34, 36, 41, 45, 46, 49, 50, 52, 54, 55]
def A : ℕ := 17124381329380984
def B : ℕ := 60343493267300831
/-- the opposites of `B` -/
def C : ℕ := 69533502102605015
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 27 ∧ listB.length = 26 := by decide +kernel
theorem symm : ∀ x : ZMod 56, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 56 B = 26 := by decide +kernel
theorem neighbors : NbOk 56 A B C := by decide +kernel
theorem checked : check 56 A B C 26 30 = true := by decide +kernel
end A26B30
theorem ramsey_B26_B30_eq_113 : BookRamsey 26 30 113 :=
  exact_case (m := 56) A26B30.A A26B30.B A26B30.C 26 30 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A26B30.symm A26B30.size A26B30.neighbors A26B30.checked

/-! ### `R(B_28, B_32) = 2·(28+32) + 1 = 121` -/
namespace A28B32
def listA : List ℕ := [2, 5, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 24, 26, 30, 34, 36, 40, 41, 42, 45, 48, 49, 50, 51, 52, 53, 55, 58]
def listB : List ℕ := [3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 18, 20, 22, 26, 27, 29, 30, 31, 33, 35, 38, 39, 40, 47, 52, 53, 54, 59]
def A : ℕ := 342035064715780004
def B : ℕ := 608128658243508952
/-- the opposites of `B` -/
def C : ℕ := 246410755970179522
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 29 ∧ listB.length = 28 := by decide +kernel
theorem symm : ∀ x : ZMod 60, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 60 B = 28 := by decide +kernel
theorem neighbors : NbOk 60 A B C := by decide +kernel
theorem checked : check 60 A B C 28 32 = true := by decide +kernel
end A28B32
theorem ramsey_B28_B32_eq_121 : BookRamsey 28 32 121 :=
  exact_case (m := 60) A28B32.A A28B32.B A28B32.C 28 32 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A28B32.symm A28B32.size A28B32.neighbors A28B32.checked

/-! ### `R(B_30, B_34) = 2·(30+34) + 1 = 129` -/
namespace A30B34
def listA : List ℕ := [1, 2, 4, 5, 8, 9, 10, 11, 13, 15, 23, 24, 25, 28, 31, 32, 33, 36, 39, 40, 41, 49, 51, 53, 54, 55, 56, 59, 60, 62, 63]
def listB : List ℕ := [2, 3, 6, 8, 9, 10, 14, 18, 20, 21, 22, 23, 27, 28, 29, 30, 32, 34, 35, 37, 39, 41, 45, 48, 51, 52, 54, 56, 57, 62]
def A : ℕ := 15702366983150415670
def B : ℕ := 4852948201922381644
/-- the opposites of `B` -/
def C : ℕ := 7333089711139403140
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 31 ∧ listB.length = 30 := by decide +kernel
theorem symm : ∀ x : ZMod 64, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 64 B = 30 := by decide +kernel
theorem neighbors : NbOk 64 A B C := by decide +kernel
theorem checked : check 64 A B C 30 34 = true := by decide +kernel
end A30B34
theorem ramsey_B30_B34_eq_129 : BookRamsey 30 34 129 :=
  exact_case (m := 64) A30B34.A A30B34.B A30B34.C 30 34 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A30B34.symm A30B34.size A30B34.neighbors A30B34.checked

/-! ### `R(B_32, B_36) = 2·(32+36) + 1 = 137` -/
namespace A32B36
def listA : List ℕ := [2, 3, 5, 6, 7, 8, 9, 12, 14, 15, 22, 23, 27, 28, 30, 32, 34, 36, 38, 40, 41, 45, 46, 53, 54, 56, 59, 60, 61, 62, 63, 65, 66]
def listB : List ℕ := [0, 3, 5, 12, 13, 15, 16, 22, 25, 29, 32, 33, 34, 35, 37, 39, 40, 41, 43, 44, 45, 46, 48, 52, 55, 56, 57, 60, 62, 65, 66, 67]
def A : ℕ := 128649936173677990892
def B : ℕ := 264276147200829009961
/-- the opposites of `B` -/
def C : ℕ := 46238537220805966159
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 33 ∧ listB.length = 32 := by decide +kernel
theorem symm : ∀ x : ZMod 68, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 68 B = 32 := by decide +kernel
theorem neighbors : NbOk 68 A B C := by decide +kernel
theorem checked : check 68 A B C 32 36 = true := by decide +kernel
end A32B36
theorem ramsey_B32_B36_eq_137 : BookRamsey 32 36 137 :=
  exact_case (m := 68) A32B36.A A32B36.B A32B36.C 32 36 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A32B36.symm A32B36.size A32B36.neighbors A32B36.checked

/-! ### `R(B_34, B_38) = 2·(34+38) + 1 = 145` -/
namespace A34B38
def listA : List ℕ := [1, 2, 3, 5, 7, 8, 10, 13, 16, 17, 20, 21, 24, 25, 26, 27, 34, 36, 38, 45, 46, 47, 48, 51, 52, 55, 56, 59, 62, 64, 65, 67, 69, 70, 71]
def listB : List ℕ := [0, 5, 6, 8, 12, 13, 14, 18, 19, 21, 22, 25, 27, 28, 29, 30, 33, 35, 42, 44, 45, 46, 55, 57, 59, 60, 61, 62, 64, 65, 66, 67, 69, 71]
def A : ℕ := 4340288374009586984366
def B : ℕ := 3237007395757170127201
/-- the opposites of `B` -/
def C : ℕ := 241855892285695376875
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 35 ∧ listB.length = 34 := by decide +kernel
theorem symm : ∀ x : ZMod 72, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 72 B = 34 := by decide +kernel
theorem neighbors : NbOk 72 A B C := by decide +kernel
theorem checked : check 72 A B C 34 38 = true := by decide +kernel
end A34B38
theorem ramsey_B34_B38_eq_145 : BookRamsey 34 38 145 :=
  exact_case (m := 72) A34B38.A A34B38.B A34B38.C 34 38 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A34B38.symm A34B38.size A34B38.neighbors A34B38.checked

/-! ### `R(B_36, B_40) = 2·(36+40) + 1 = 153` -/
namespace A36B40
def listA : List ℕ := [1, 3, 5, 6, 10, 16, 17, 18, 21, 24, 26, 27, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 49, 50, 52, 55, 58, 59, 60, 66, 70, 71, 73, 75]
def listB : List ℕ := [0, 2, 3, 5, 6, 7, 9, 11, 13, 14, 17, 19, 22, 25, 26, 27, 29, 30, 31, 32, 39, 40, 42, 48, 52, 53, 57, 58, 59, 60, 61, 66, 71, 72, 73, 75]
def A : ℕ := 50841286623476052329578
def B : ℕ := 54385482898455575292653
/-- the opposites of `B` -/
def C : ℕ := 32665314863616174818363
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 37 ∧ listB.length = 36 := by decide +kernel
theorem symm : ∀ x : ZMod 76, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 76 B = 36 := by decide +kernel
theorem neighbors : NbOk 76 A B C := by decide +kernel
theorem checked : check 76 A B C 36 40 = true := by decide +kernel
end A36B40
theorem ramsey_B36_B40_eq_153 : BookRamsey 36 40 153 :=
  exact_case (m := 76) A36B40.A A36B40.B A36B40.C 36 40 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A36B40.symm A36B40.size A36B40.neighbors A36B40.checked

/-! ### `R(B_38, B_42) = 2·(38+42) + 1 = 161` -/
namespace A38B42
def listA : List ℕ := [2, 3, 6, 10, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 42, 48, 49, 51, 53, 54, 55, 56, 58, 59, 60, 62, 64, 65, 70, 74, 77, 78]
def listB : List ℕ := [0, 1, 2, 3, 9, 10, 15, 16, 18, 21, 25, 27, 29, 30, 32, 33, 35, 40, 42, 44, 48, 52, 55, 57, 58, 60, 61, 62, 64, 65, 68, 69, 70, 71, 75, 76, 78, 79]
def A : ℕ := 473479347651296569427020
def B : ℕ := 1024522262742861655410191
/-- the opposites of `B` -/
def C : ℕ := 1061412444276485173124663
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 39 ∧ listB.length = 38 := by decide +kernel
theorem symm : ∀ x : ZMod 80, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 80 B = 38 := by decide +kernel
theorem neighbors : NbOk 80 A B C := by decide +kernel
theorem checked : check 80 A B C 38 42 = true := by decide +kernel
end A38B42
theorem ramsey_B38_B42_eq_161 : BookRamsey 38 42 161 :=
  exact_case (m := 80) A38B42.A A38B42.B A38B42.C 38 42 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A38B42.symm A38B42.size A38B42.neighbors A38B42.checked

/-! ### `R(B_40, B_44) = 2·(40+44) + 1 = 169` -/
namespace A40B44
def listA : List ℕ := [3, 8, 9, 11, 12, 13, 19, 21, 22, 23, 24, 26, 27, 29, 31, 32, 35, 36, 38, 40, 42, 44, 46, 48, 49, 52, 53, 55, 57, 58, 60, 61, 62, 63, 65, 71, 72, 73, 75, 76, 81]
def listB : List ℕ := [0, 2, 3, 4, 6, 7, 8, 9, 12, 16, 21, 22, 24, 27, 28, 29, 32, 35, 36, 44, 46, 47, 48, 49, 50, 53, 54, 57, 58, 59, 60, 64, 65, 66, 72, 74, 75, 77, 81, 83]
def A : ℕ := 2547771387642318831500040
def B : ℕ := 12301896006032492242998237
/-- the opposites of `B` -/
def C : ℕ := 9034197475165609788184203
theorem lists : A = ofList listA ∧ B = ofList listB ∧ listA.length = 41 ∧ listB.length = 40 := by decide +kernel
theorem symm : ∀ x : ZMod 84, bit A (-x) = bit A x := by decide +kernel
theorem size : pop 84 B = 40 := by decide +kernel
theorem neighbors : NbOk 84 A B C := by decide +kernel
theorem checked : check 84 A B C 40 44 = true := by decide +kernel
end A40B44
theorem ramsey_B40_B44_eq_169 : BookRamsey 40 44 169 :=
  exact_case (m := 84) A40B44.A A40B44.B A40B44.C 40 44 (by norm_num) rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide, by norm_num⟩)))) A40B44.symm A40B44.size A40B44.neighbors A40B44.checked

end BookTheorem

#print axioms BookTheorem.rule
#print axioms BookTheorem.budget
#print axioms BookTheorem.parabola
#print axioms BookTheorem.upper_general
#print axioms BookTheorem.general
#print axioms BookTheorem.upper0
#print axioms BookTheorem.upper1
#print axioms BookTheorem.upper2
#print axioms BookTheorem.upper3
#print axioms BookTheorem.upper4
#print axioms BookTheorem.general_exact
#print axioms BookTheorem.ramsey_B1_B1_eq_6
#print axioms BookTheorem.ramsey_B2_B5_eq_16
#print axioms BookTheorem.ramsey_B4_B6_eq_22
#print axioms BookTheorem.ramsey_B32_B32_eq_129
#print axioms BookTheorem.A32B32.lists
#print axioms BookTheorem.ramsey_B35_B35_eq_141
#print axioms BookTheorem.A35B35.lists
#print axioms BookTheorem.ramsey_B40_B40_eq_161
#print axioms BookTheorem.A40B40.lists
#print axioms BookTheorem.ramsey_B44_B44_eq_177
#print axioms BookTheorem.A44B44.lists
#print axioms BookTheorem.ramsey_B52_B52_eq_209
#print axioms BookTheorem.A52B52.lists
#print axioms BookTheorem.ramsey_B62_B62_eq_249
#print axioms BookTheorem.A62B62.lists
#print axioms BookTheorem.ramsey_B63_B64_eq_255
#print axioms BookTheorem.A63B64.lists
#print axioms BookTheorem.ramsey_B64_B65_eq_259
#print axioms BookTheorem.A64B65.lists
#print axioms BookTheorem.ramsey_B67_B68_eq_271
#print axioms BookTheorem.A67B68.lists
#print axioms BookTheorem.ramsey_B72_B73_eq_291
#print axioms BookTheorem.A72B73.lists
#print axioms BookTheorem.ramsey_B77_B78_eq_311
#print axioms BookTheorem.A77B78.lists
#print axioms BookTheorem.ramsey_B80_B81_eq_323
#print axioms BookTheorem.A80B81.lists
#print axioms BookTheorem.ramsey_B108_B109_eq_435
#print axioms BookTheorem.A108B109.lists
#print axioms BookTheorem.ramsey_B30_B32_eq_125
#print axioms BookTheorem.A30B32.lists
#print axioms BookTheorem.ramsey_B32_B34_eq_133
#print axioms BookTheorem.A32B34.lists
#print axioms BookTheorem.ramsey_B34_B36_eq_141
#print axioms BookTheorem.A34B36.lists
#print axioms BookTheorem.ramsey_B36_B38_eq_149
#print axioms BookTheorem.A36B38.lists
#print axioms BookTheorem.ramsey_B38_B40_eq_157
#print axioms BookTheorem.A38B40.lists
#print axioms BookTheorem.ramsey_B42_B44_eq_173
#print axioms BookTheorem.A42B44.lists
#print axioms BookTheorem.ramsey_B44_B46_eq_181
#print axioms BookTheorem.A44B46.lists
#print axioms BookTheorem.ramsey_B48_B50_eq_197
#print axioms BookTheorem.A48B50.lists
#print axioms BookTheorem.ramsey_B56_B58_eq_229
#print axioms BookTheorem.A56B58.lists
#print axioms BookTheorem.ramsey_B60_B62_eq_245
#print axioms BookTheorem.A60B62.lists
#print axioms BookTheorem.ramsey_B66_B68_eq_269
#print axioms BookTheorem.A66B68.lists
#print axioms BookTheorem.ramsey_B12_B15_eq_55
#print axioms BookTheorem.A12B15.lists
#print axioms BookTheorem.ramsey_B15_B18_eq_67
#print axioms BookTheorem.A15B18.lists
#print axioms BookTheorem.ramsey_B16_B19_eq_71
#print axioms BookTheorem.A16B19.lists
#print axioms BookTheorem.ramsey_B18_B21_eq_79
#print axioms BookTheorem.A18B21.lists
#print axioms BookTheorem.ramsey_B20_B23_eq_87
#print axioms BookTheorem.A20B23.lists
#print axioms BookTheorem.ramsey_B21_B24_eq_91
#print axioms BookTheorem.A21B24.lists
#print axioms BookTheorem.ramsey_B22_B25_eq_95
#print axioms BookTheorem.A22B25.lists
#print axioms BookTheorem.ramsey_B24_B27_eq_103
#print axioms BookTheorem.A24B27.lists
#print axioms BookTheorem.ramsey_B25_B28_eq_107
#print axioms BookTheorem.A25B28.lists
#print axioms BookTheorem.ramsey_B26_B29_eq_111
#print axioms BookTheorem.A26B29.lists
#print axioms BookTheorem.ramsey_B27_B30_eq_115
#print axioms BookTheorem.A27B30.lists
#print axioms BookTheorem.ramsey_B28_B31_eq_119
#print axioms BookTheorem.A28B31.lists
#print axioms BookTheorem.ramsey_B29_B32_eq_123
#print axioms BookTheorem.A29B32.lists
#print axioms BookTheorem.ramsey_B30_B33_eq_127
#print axioms BookTheorem.A30B33.lists
#print axioms BookTheorem.ramsey_B31_B34_eq_131
#print axioms BookTheorem.A31B34.lists
#print axioms BookTheorem.ramsey_B32_B35_eq_135
#print axioms BookTheorem.A32B35.lists
#print axioms BookTheorem.ramsey_B33_B36_eq_139
#print axioms BookTheorem.A33B36.lists
#print axioms BookTheorem.ramsey_B35_B38_eq_147
#print axioms BookTheorem.A35B38.lists
#print axioms BookTheorem.ramsey_B36_B39_eq_151
#print axioms BookTheorem.A36B39.lists
#print axioms BookTheorem.ramsey_B37_B40_eq_155
#print axioms BookTheorem.A37B40.lists
#print axioms BookTheorem.ramsey_B38_B41_eq_159
#print axioms BookTheorem.A38B41.lists
#print axioms BookTheorem.ramsey_B40_B43_eq_167
#print axioms BookTheorem.A40B43.lists
#print axioms BookTheorem.ramsey_B41_B44_eq_171
#print axioms BookTheorem.A41B44.lists
#print axioms BookTheorem.ramsey_B42_B45_eq_175
#print axioms BookTheorem.A42B45.lists
#print axioms BookTheorem.ramsey_B8_B12_eq_41
#print axioms BookTheorem.A8B12.lists
#print axioms BookTheorem.ramsey_B10_B14_eq_49
#print axioms BookTheorem.A10B14.lists
#print axioms BookTheorem.ramsey_B12_B16_eq_57
#print axioms BookTheorem.A12B16.lists
#print axioms BookTheorem.ramsey_B14_B18_eq_65
#print axioms BookTheorem.A14B18.lists
#print axioms BookTheorem.ramsey_B16_B20_eq_73
#print axioms BookTheorem.A16B20.lists
#print axioms BookTheorem.ramsey_B18_B22_eq_81
#print axioms BookTheorem.A18B22.lists
#print axioms BookTheorem.ramsey_B20_B24_eq_89
#print axioms BookTheorem.A20B24.lists
#print axioms BookTheorem.ramsey_B22_B26_eq_97
#print axioms BookTheorem.A22B26.lists
#print axioms BookTheorem.ramsey_B24_B28_eq_105
#print axioms BookTheorem.A24B28.lists
#print axioms BookTheorem.ramsey_B26_B30_eq_113
#print axioms BookTheorem.A26B30.lists
#print axioms BookTheorem.ramsey_B28_B32_eq_121
#print axioms BookTheorem.A28B32.lists
#print axioms BookTheorem.ramsey_B30_B34_eq_129
#print axioms BookTheorem.A30B34.lists
#print axioms BookTheorem.ramsey_B32_B36_eq_137
#print axioms BookTheorem.A32B36.lists
#print axioms BookTheorem.ramsey_B34_B38_eq_145
#print axioms BookTheorem.A34B38.lists
#print axioms BookTheorem.ramsey_B36_B40_eq_153
#print axioms BookTheorem.A36B40.lists
#print axioms BookTheorem.ramsey_B38_B42_eq_161
#print axioms BookTheorem.A38B42.lists
#print axioms BookTheorem.ramsey_B40_B44_eq_169
#print axioms BookTheorem.A40B44.lists
