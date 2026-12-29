import Mixta
set_option maxHeartbeats 1000000
open Finset BigOperators

/-! # The tournament theorem
A symmetric matrix `V` of order `2k` (`k = 2m+1` odd) with zeros exactly on the diagonal and on a perfect matching, signs elsewhere
and `V² = (2k-2) I` exists if and only if there is a signed tournament matrix `Z` of order `k` with `Z Zᵀ = m I`. Then `k = 2t²+1`. -/
namespace K2nRamsey

/-- Symmetric, zero exactly at the diagonal and at the pairs `x, p x`, signs elsewhere, square `c I`. -/
structure IsFigure {β : Type} [Fintype β] [DecidableEq β] (p : β → β) (V : β → β → ℤ) (c : ℤ) : Prop where
  inv : ∀ x, p (p x) = x
  nofix : ∀ x, p x ≠ x
  symm : ∀ x y, V x y = V y x
  zero : ∀ x, V x x = 0
  pair : ∀ x, V x (p x) = 0
  sign : ∀ x y, y ≠ x → y ≠ p x → V x y = 1 ∨ V x y = -1
  sq : ∀ x y, ∑ z, V x z * V y z = if x = y then c else 0

/-- Zero diagonal, for `i ≠ j` exactly one of `Z i j`, `Z j i` is nonzero and it is a sign, rows orthogonal of weight `m`. -/
structure IsTournament {α : Type} [Fintype α] [DecidableEq α] (Z : α → α → ℤ) (m : ℤ) : Prop where
  diag : ∀ i, Z i i = 0
  one : ∀ i j, i ≠ j → (Z i j = 0 ∧ (Z j i = 1 ∨ Z j i = -1)) ∨ (Z j i = 0 ∧ (Z i j = 1 ∨ Z i j = -1))
  row : ∀ i j, ∑ l, Z i l * Z j l = if i = j then m else 0

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Product and sum of a list of signs. -/
theorem prod_signs {ι : Type} (s : Finset ι) (f : ι → ℤ) (h : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    ∃ n : ℕ, ∏ x ∈ s, f x = (-1) ^ n ∧ ∑ x ∈ s, f x = s.card - 2 * n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, h1, h2⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, h1, h2]
    rcases h a (mem_insert_self _ _) with e | e
    · exact ⟨n, by rw [e, one_mul], by rw [e]; push_cast; ring⟩
    · exact ⟨n + 1, by rw [e, pow_succ]; ring, by rw [e]; push_cast; ring⟩

/-- Entry of `V` with the zeros replaced by 1. -/
def full (V : α × Bool → α × Bool → ℤ) (x l : α × Bool) : ℤ := if l.1 = x.1 then 1 else V x l
/-- Product of the nonzero entries of a row. -/
def rowProd (V : α × Bool → α × Bool → ℤ) (x : α × Bool) : ℤ := ∏ l, full V x l

section
variable {V : α × Bool → α × Bool → ℤ} {m : ℕ}

theorem sgn (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V c) {x y : α × Bool} (e : y.1 ≠ x.1) : V x y = 1 ∨ V x y = -1 :=
  h.sign x y (fun q => e (by rw [q])) (fun q => e (by rw [q]))

theorem same (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V c) (i : α) (b d : Bool) : V (i, b) (i, d) = 0 := by
  by_cases e : d = b
  · rw [e]; exact h.zero _
  · have : d = !b := by cases b <;> cases d <;> simp_all
    rw [this]; exact h.pair (i, b)

theorem full_sign (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V c) (x l : α × Bool) : full V x l = 1 ∨ full V x l = -1 := by
  unfold full; split_ifs with e
  · exact .inl rfl
  · exact sgn h e

theorem rowProd_sign (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V c) (x : α × Bool) : rowProd V x = 1 ∨ rowProd V x = -1 := by
  obtain ⟨n, e, _⟩ := prod_signs univ (full V x) fun l _ => full_sign h x l
  rw [rowProd, e]; exact neg_one_pow_eq_or ℤ n

/-- Two rows from different pairs. -/
theorem two_rows (hα : Fintype.card α = 2 * m + 1) (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V (4 * m)) {x y : α × Bool}
    (e : x.1 ≠ y.1) : rowProd V x * rowProd V y =
      -(V y (x.1, false) * V y (x.1, true) * (V x (y.1, false) * V x (y.1, true))) := by
  have pick (g : α × Bool → ℤ) (i : α) : ∑ l : α × Bool, (if l.1 = i then g l else 0) = g (i, false) + g (i, true) := by
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · simp [add_comm]
    · intro j _ hj; simp [hj]
    · intro q; exact absurd (mem_univ _) q
  obtain ⟨n, h1, h2⟩ := prod_signs univ (fun l => full V x l * full V y l) fun l _ => by
    rcases full_sign h x l with a | a <;> rcases full_sign h y l with b | b <;> simp [a, b]
  have s : ∑ l, full V x l * full V y l =
      ∑ l, V x l * V y l + (∑ l : α × Bool, (if l.1 = x.1 then V y l else 0) + ∑ l : α × Bool, (if l.1 = y.1 then V x l else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    obtain ⟨i, b⟩ := x; obtain ⟨j, d⟩ := y; obtain ⟨u, w⟩ := l
    simp only [full] at e ⊢
    by_cases a : u = i
    · subst a; simp [e, same h]
    · by_cases a' : u = j
      · subst a'; simp [a, same h]
      · simp [a, a']
  rw [s, pick, pick, h.sq, if_neg (fun q => e (by rw [q])), card_univ, Fintype.card_prod, hα, Fintype.card_bool] at h2
  rw [rowProd, rowProd, ← prod_mul_distrib, h1]
  have odd (hn : n % 2 = 1) : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.2 hn)
  have even (hn : n % 2 = 0) : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.2 hn)
  push_cast at h2
  rcases sgn h (x := y) (y := (x.1, false)) e with a | a <;> rcases sgn h (x := y) (y := (x.1, true)) e with b | b <;>
  rcases sgn h (x := x) (y := (y.1, false)) e.symm with u | u <;> rcases sgn h (x := x) (y := (y.1, true)) e.symm with w | w <;>
  rw [a, b, u, w] at h2 ⊢ <;> first | (rw [odd (by omega)]; norm_num) | (rw [even (by omega)]; norm_num)

/-- The product of all the rows is 1: every entry appears twice. -/
theorem prod_rows (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V c) : ∏ x, rowProd V x = 1 := by
  have fs (x l : α × Bool) : full V x l = full V l x := by
    unfold full
    by_cases e : l.1 = x.1
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (fun q => e q.symm), h.symm]
  simp only [rowProd]
  rw [← Fintype.prod_prod_type']
  refine prod_involution (fun a _ => (a.2, a.1)) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
  · rintro ⟨x, l⟩ _
    show full V x l * full V l x = 1
    rw [← fs x l]; rcases full_sign h x l with e | e <;> rw [e] <;> norm_num
  · rintro ⟨x, l⟩ _ ne q
    have : l = x := congrArg Prod.fst q
    subst this
    exact ne (by simp [full])

/-- **The two rows of a pair have the same product** (here `k` odd is used). -/
theorem rows_eq (hα : Fintype.card α = 2 * m + 1) (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V (4 * m)) (i : α) :
    rowProd V (i, true) = rowProd V (i, false) := by
  have sq (x) : rowProd V x * rowProd V x = 1 := by rcases rowProd_sign h x with e | e <;> rw [e] <;> norm_num
  have const (j : α) : rowProd V (j, false) * rowProd V (j, true) = rowProd V (i, false) * rowProd V (i, true) := by
    by_cases e : i = j
    · rw [e]
    · have a := two_rows hα h (x := (i, false)) (y := (j, false)) e
      have b := two_rows hα h (x := (i, true)) (y := (j, true)) e
      have q : rowProd V (i, false) * rowProd V (j, false) = rowProd V (i, true) * rowProd V (j, true) := by
        rw [a, b]
        rw [h.symm (j, false) (i, false), h.symm (j, false) (i, true), h.symm (j, true) (i, false), h.symm (j, true) (i, true)]
        rcases sgn h (x := (i, false)) (y := (j, false)) (fun q => e q.symm) with u | u <;>
        rcases sgn h (x := (i, true)) (y := (j, true)) (fun q => e q.symm) with w | w <;> rw [u, w] <;> ring
      have s1 := sq (i, true); have s2 := sq (j, false)
      calc rowProd V (j, false) * rowProd V (j, true)
          = rowProd V (j, false) * rowProd V (j, true) * (rowProd V (i, true) * rowProd V (i, true)) := by rw [s1, mul_one]
        _ = rowProd V (j, false) * rowProd V (i, true) * (rowProd V (i, true) * rowProd V (j, true)) := by ring
        _ = rowProd V (j, false) * rowProd V (i, true) * (rowProd V (i, false) * rowProd V (j, false)) := by rw [q]
        _ = rowProd V (j, false) * rowProd V (j, false) * (rowProd V (i, false) * rowProd V (i, true)) := by ring
        _ = _ := by rw [s2, one_mul]
  have all := prod_rows h
  rw [Fintype.prod_prod_type] at all
  simp only [Fintype.prod_bool] at all
  have all' : ∏ j : α, (rowProd V (i, false) * rowProd V (i, true)) = 1 := by
    rw [← all]; exact prod_congr rfl fun j _ => by rw [← const j, mul_comm]
  rw [prod_const, card_univ, hα] at all'
  rcases rowProd_sign h (i, false) with u | u <;> rcases rowProd_sign h (i, true) with w | w <;> rw [u, w] at all' ⊢
  · exfalso; rw [one_mul, Odd.neg_one_pow ⟨m, rfl⟩] at all'; norm_num at all'
  · exfalso; rw [mul_one, Odd.neg_one_pow ⟨m, rfl⟩] at all'; norm_num at all'

/-- The two relations between the four entries of two pairs, zeros included. -/
theorem cross (hα : Fintype.card α = 2 * m + 1) (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V (4 * m)) (j l : α) :
    rowProd V (l, false) * V (j, false) (l, true) = -(rowProd V (j, false) * V (j, true) (l, false)) ∧
    rowProd V (l, false) * V (j, false) (l, false) = -(rowProd V (j, false) * V (j, true) (l, true)) := by
  by_cases e : j = l
  · subst e; simp [same h]
  · have a := two_rows hα h (x := (j, false)) (y := (l, false)) e
    have b := two_rows hα h (x := (j, false)) (y := (l, true)) e
    rw [rows_eq hα h l] at b
    rw [h.symm (l, false) (j, false), h.symm (l, false) (j, true)] at a
    rw [h.symm (l, true) (j, false), h.symm (l, true) (j, true)] at b
    have ne : l ≠ j := fun q => e q.symm
    rcases sgn h (x := (j, false)) (y := (l, false)) ne with u | u <;> rcases sgn h (x := (j, false)) (y := (l, true)) ne with v | v <;>
    rcases sgn h (x := (j, true)) (y := (l, false)) ne with w | w <;> rcases sgn h (x := (j, true)) (y := (l, true)) ne with z | z <;>
    rcases rowProd_sign h (j, false) with r | r <;> rcases rowProd_sign h (l, false) with s | s <;>
    rw [u, v, w, r, s] at a <;> rw [u, v, z, r, s] at b <;> rw [u, v, w, z, r, s] <;>
    first | (norm_num; done) | (exfalso; norm_num at a; done) | (exfalso; norm_num at b)

/-- **From the figure to the tournament.** -/
theorem tournament_of_figure (hα : Fintype.card α = 2 * m + 1) (h : IsFigure (fun x : α × Bool => (x.1, !x.2)) V (4 * m)) :
    ∃ Z : α → α → ℤ, IsTournament Z m := by
  set r : α → ℤ := fun i => rowProd V (i, false) with hr
  have r1 (i) : r i = 1 ∨ r i = -1 := rowProd_sign h _
  have rr (i) : r i * r i = 1 := by rcases r1 i with e | e <;> rw [e] <;> norm_num
  let T : α → α → ℤ := fun i j => V (i, false) (j, false) + r j * V (i, false) (j, true)
  have c1 (j l : α) : r l * V (j, false) (l, true) = -(r j * V (j, true) (l, false)) := (cross hα h j l).1
  have c2 (j l : α) : r l * V (j, false) (l, false) = -(r j * V (j, true) (l, true)) := (cross hα h j l).2
  have back (i j : α) : T j i = V (i, false) (j, false) - r j * V (i, false) (j, true) := by
    show V (j, false) (i, false) + r i * V (j, false) (i, true) = _
    rw [h.symm (j, false) (i, false), h.symm (j, false) (i, true), c1 i j]; ring
  have row (i j : α) : ∑ l, T i l * T j l = if i = j then 4 * (m : ℤ) else 0 := by
    have pt (l : α) : T i l * T j l = (V (i, false) (l, true) * V (j, false) (l, true) + V (i, false) (l, false) * V (j, false) (l, false))
        - r j * (V (i, false) (l, true) * V (j, true) (l, true) + V (i, false) (l, false) * V (j, true) (l, false)) := by
      show (V (i, false) (l, false) + r l * V (i, false) (l, true)) * (V (j, false) (l, false) + r l * V (j, false) (l, true)) = _
      linear_combination V (i, false) (l, true) * V (j, false) (l, true) * rr l + V (i, false) (l, false) * c1 j l + V (i, false) (l, true) * c2 j l
    rw [sum_congr rfl fun l _ => pt l, sum_sub_distrib, ← mul_sum]
    have a := h.sq (i, false) (j, false); have b := h.sq (i, false) (j, true)
    rw [Fintype.sum_prod_type] at a b
    simp only [Fintype.sum_bool] at a b
    rw [a, b]; simp
  have ev (i j : α) : ∃ z, T i j = 2 * z := by
    by_cases e : i = j
    · subst e; exact ⟨0, by simp [T, same h]⟩
    · have ne : j ≠ i := fun q => e q.symm
      rcases sgn h (x := (i, false)) (y := (j, false)) ne with u | u <;> rcases sgn h (x := (i, false)) (y := (j, true)) ne with v | v <;>
      rcases r1 j with s | s <;>
      · have t : T i j = 0 ∨ T i j = 2 ∨ T i j = -2 := by
          show V (i, false) (j, false) + r j * V (i, false) (j, true) = 0 ∨ V (i, false) (j, false) + r j * V (i, false) (j, true) = 2 ∨
            V (i, false) (j, false) + r j * V (i, false) (j, true) = -2
          rw [u, v, s]; norm_num
        rcases t with t | t | t
        · exact ⟨0, by rw [t]; norm_num⟩
        · exact ⟨1, by rw [t]; norm_num⟩
        · exact ⟨-1, by rw [t]; norm_num⟩
  choose Z hZ using ev
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i; have := hZ i i; simp only [T, same h] at this; linarith
  · intro i j e
    have ne : j ≠ i := fun q => e q.symm
    have a := hZ i j; have b := hZ j i; rw [back i j] at b
    simp only [T] at a
    rcases sgn h (x := (i, false)) (y := (j, false)) ne with u | u <;> rcases sgn h (x := (i, false)) (y := (j, true)) ne with v | v <;>
    rcases r1 j with s | s <;> rw [u, v, s] at a b <;> omega
  · intro i j
    have a := row i j
    have b : ∑ l, T i l * T j l = 4 * ∑ l, Z i l * Z j l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by rw [hZ i l, hZ j l]; ring
    rw [b] at a; split_ifs at a ⊢ <;> linarith

end

/-! ## Back from the tournament to the figure -/
section Back
variable {Z : α → α → ℤ} {m : ℕ}

/-- `V = [[Z + Zᵀ, Z - Zᵀ], [Zᵀ - Z, -Z - Zᵀ]]`. -/
def fig (Z : α → α → ℤ) : α × Bool → α × Bool → ℤ
  | (i, false), (j, false) => Z i j + Z j i
  | (i, false), (j, true) => Z i j - Z j i
  | (i, true), (j, false) => Z j i - Z i j
  | (i, true), (j, true) => -(Z i j + Z j i)

theorem diag_weight (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m) (h0 : m = 0) (i j : α) : Z i j = 0 := by
  have : Fintype.card α ≤ 1 := by omega
  rw [Fintype.card_le_one_iff.1 this j i]; exact h.diag i

/-- The columns are orthogonal too. -/
theorem col (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m) (i j : α) : ∑ l, Z l i * Z l j = if i = j then (m : ℤ) else 0 := by
  by_cases h0 : m = 0
  · simp [diag_weight hα h h0, h0]
  · have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast h0
    let M : Matrix α α ℚ := fun i j => (Z i j : ℚ)
    have a : ((m : ℚ)⁻¹ • M) * M.transpose = 1 := by
      ext x y
      rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
      have := congrArg (fun z : ℤ => (z : ℚ)) (h.row x y)
      push_cast at this
      simp only [M, Matrix.transpose_apply, this, smul_eq_mul]
      split_ifs <;> simp [m0]
    have b := mul_eq_one_comm.1 a
    have c := congrFun (congrFun b i) j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply] at c
    simp only [M, Matrix.transpose_apply, smul_eq_mul] at c
    have d : (∑ l, (Z l i : ℚ) * Z l j) = if i = j then (m : ℚ) else 0 := by
      have : (∑ l, (Z l i : ℚ) * Z l j) = m * ((m : ℚ)⁻¹ * ∑ l, (Z l i : ℚ) * Z l j) := by rw [← mul_assoc, mul_inv_cancel₀ m0, one_mul]
      rw [this, c]; split_ifs <;> simp
    have e : ((∑ l, Z l i * Z l j : ℤ) : ℚ) = ((if i = j then (m : ℤ) else 0 : ℤ) : ℚ) := by push_cast; rw [d]
    exact_mod_cast e

/-- **From the tournament to the figure.** -/
theorem figure_of_tournament (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m) :
    IsFigure (fun x : α × Bool => (x.1, !x.2)) (fig Z) (4 * m) where
  inv := by rintro ⟨i, b⟩; simp
  nofix := by rintro ⟨i, b⟩ e; cases b <;> simp at e
  symm := by rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> simp only [fig] <;> ring
  zero := by rintro ⟨i, _ | _⟩ <;> simp [fig, h.diag]
  pair := by rintro ⟨i, _ | _⟩ <;> simp [fig]
  sign := by
    rintro ⟨i, b⟩ ⟨j, d⟩ e1 e2
    have ne : i ≠ j := by
      rintro rfl
      cases b <;> cases d <;> simp_all
    rcases h.one i j ne with ⟨p, q | q⟩ | ⟨p, q | q⟩ <;> cases b <;> cases d <;> simp [fig, p, q]
  sq := by
    have R := h.row
    have C := col hα h
    have pt1 (i j : α) : ∑ l, ((Z i l + Z l i) * (Z j l + Z l j) + (Z i l - Z l i) * (Z j l - Z l j)) = if i = j then 4 * (m : ℤ) else 0 := by
      have : ∀ l, (Z i l + Z l i) * (Z j l + Z l j) + (Z i l - Z l i) * (Z j l - Z l j) = 2 * (Z i l * Z j l) + 2 * (Z l i * Z l j) := fun l => by ring
      rw [sum_congr rfl fun l _ => this l, sum_add_distrib, ← mul_sum, ← mul_sum, R, C]; split_ifs <;> ring
    have pt2 (i j : α) : ∑ l, ((Z i l + Z l i) * (Z l j - Z j l) - (Z i l - Z l i) * (Z j l + Z l j)) = 0 := by
      have : ∀ l, (Z i l + Z l i) * (Z l j - Z j l) - (Z i l - Z l i) * (Z j l + Z l j) = 2 * (Z l i * Z l j) - 2 * (Z i l * Z j l) := fun l => by ring
      rw [sum_congr rfl fun l _ => this l, sum_sub_distrib, ← mul_sum, ← mul_sum, R, C]; ring
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;> rw [Fintype.sum_prod_type] <;> simp only [Fintype.sum_bool, fig]
    · rw [← (by simp : (if i = j then 4 * (m : ℤ) else 0) = if (i, false) = (j, false) then 4 * (m : ℤ) else 0), ← pt1 i j]
      exact sum_congr rfl fun l _ => by ring
    · rw [if_neg (by simp), ← pt2 i j]; exact sum_congr rfl fun l _ => by ring
    · rw [if_neg (by simp), ← pt2 j i]; exact sum_congr rfl fun l _ => by ring
    · rw [← (by simp : (if i = j then 4 * (m : ℤ) else 0) = if (i, true) = (j, true) then 4 * (m : ℤ) else 0), ← pt1 i j]
      exact sum_congr rfl fun l _ => by ring

/-- **The size:** the weight is a square, so the order is `2t²+1`. -/
theorem size (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m) : ∃ t, m = t * t := by
  let M : Matrix α α ℤ := fun i j => Z i j
  have a : M * M.transpose = (m : ℤ) • (1 : Matrix α α ℤ) := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [M, Matrix.transpose_apply, h.row, smul_eq_mul]; split_ifs <;> simp
  have b := congrArg Matrix.det a
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one, hα] at b
  have c : M.det.natAbs * M.det.natAbs = (m ^ m * m ^ m) * m := by
    have := congrArg Int.natAbs b
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    rw [this]; ring
  rcases Nat.eq_zero_or_pos m with e | e
  · exact ⟨0, e⟩
  · have p : 0 < m ^ m := Nat.pow_pos e
    have d : m ^ m ∣ M.det.natAbs := by
      refine (Nat.pow_dvd_pow_iff two_ne_zero).1 ?_
      rw [sq, sq, c]; exact dvd_mul_right _ _
    obtain ⟨t, ht⟩ := d
    refine ⟨t, ?_⟩
    rw [ht] at c
    have : (m ^ m * m ^ m) * (t * t) = (m ^ m * m ^ m) * m := by rw [← c]; ring
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos p p) this).symm


end Back

/-! ## Any set of `2k` points with any perfect matching -/
/-- A perfect matching is a set of pairs `(i, false), (i, true)`. -/
theorem exists_pairs {β : Type} [Fintype β] [DecidableEq β] (p : β → β) (hp : ∀ x, p (p x) = x) (hf : ∀ x, p x ≠ x) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (e : β ≃ α × Bool), ∀ x, e (p x) = ((e x).1, !(e x).2) := by
  let g := Fintype.equivFin β
  have tri (x : β) (h : ¬ g x < g (p x)) : g (p x) < g (p (p x)) := by
    rw [hp]; exact lt_of_le_of_ne (not_lt.1 h) (fun e => hf x (g.injective e))
  have anti (x : β) (h : g x < g (p x)) : ¬ g (p x) < g x := not_lt.2 h.le
  let e : β ≃ {x : β // g x < g (p x)} × Bool :=
    { toFun := fun x => if h : g x < g (p x) then (⟨x, h⟩, false) else (⟨p x, tri x h⟩, true)
      invFun := fun a => if a.2 then p a.1.1 else a.1.1
      left_inv := fun x => by
        by_cases h : g x < g (p x)
        · simp [h]
        · simp [h, hp]
      right_inv := by
        rintro ⟨⟨x, h⟩, _ | _⟩
        · simp [h]
        · have := anti x h
          simp [this, hp] }
  refine ⟨_, inferInstance, inferInstance, e, fun x => ?_⟩
  by_cases h : g x < g (p x)
  · have := anti x h
    simp [e, h, this, hp]
  · have := tri x h
    simp [e, h, this]

theorem IsFigure.move {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : β → β} {V : β → β → ℤ} {c : ℤ}
    (h : IsFigure p V c) (e : β ≃ γ) (q : γ → γ) (hq : ∀ x, e (p x) = q (e x)) :
    IsFigure q (fun a b => V (e.symm a) (e.symm b)) c := by
  have k (a : γ) : e.symm (q a) = p (e.symm a) := by rw [Equiv.symm_apply_eq, hq, Equiv.apply_symm_apply]
  refine ⟨fun a => ?_, fun a w => ?_, fun a b => h.symm _ _, fun a => h.zero _, fun a => ?_, fun a b x y => ?_, fun a b => ?_⟩
  · apply e.symm.injective; rw [k, k, h.inv]
  · apply h.nofix (e.symm a); rw [← k, w]
  · show V _ (e.symm (q a)) = 0
    rw [k]; exact h.pair _
  · exact h.sign _ _ (fun w => x (e.symm.injective w)) (fun w => y (e.symm.injective (by rw [w, k])))
  · show ∑ z, V (e.symm a) (e.symm z) * V (e.symm b) (e.symm z) = _
    rw [Equiv.sum_comp e.symm (fun z => V (e.symm a) z * V (e.symm b) z), h.sq]
    simp only [e.symm.injective.eq_iff]

theorem IsTournament.move {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {Z : β → β → ℤ} {c : ℤ}
    (h : IsTournament Z c) (e : β ≃ γ) : IsTournament (fun a b => Z (e.symm a) (e.symm b)) c := by
  refine ⟨fun a => h.diag _, fun a b x => h.one _ _ (e.symm.injective.ne x), fun a b => ?_⟩
  show ∑ z, Z (e.symm a) (e.symm z) * Z (e.symm b) (e.symm z) = _
  rw [Equiv.sum_comp e.symm (fun z => Z (e.symm a) z * Z (e.symm b) z), h.row]
  simp only [e.symm.injective.eq_iff]

/-- **The tournament theorem.** With `k = 2m+1`: the figure on `2k` points exists if and only if the tournament of order `k` exists. -/
theorem figure_iff (m : ℕ) :
    (∃ (p : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1))) (V : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1)) → ℤ), IsFigure p V (4 * m)) ↔
      ∃ Z : Fin (2 * m + 1) → Fin (2 * m + 1) → ℤ, IsTournament Z m := by
  constructor
  · rintro ⟨p, V, h⟩
    obtain ⟨α, _, _, e, he⟩ := exists_pairs p h.inv h.nofix
    have hα : Fintype.card α = 2 * m + 1 := by
      have := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this; omega
    obtain ⟨Z, hZ⟩ := tournament_of_figure hα (h.move e (fun x => (x.1, !x.2)) he)
    exact ⟨_, hZ.move (Fintype.equivFinOfCardEq hα)⟩
  · rintro ⟨Z, h⟩
    have f := figure_of_tournament (Fintype.card_fin _) h
    let e : Fin (2 * m + 1) × Bool ≃ Fin (2 * (2 * m + 1)) := Fintype.equivFinOfCardEq (by simp; ring)
    exact ⟨fun a => e ((e.symm a).1, !(e.symm a).2), _, f.move e _ fun x => by simp⟩

/-- If `m` is not a square there is no figure on `2(2m+1)` points. -/
theorem no_figure (m : ℕ) (hm : ∀ t, m ≠ t * t) :
    ¬ ∃ (p : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1))) (V : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1)) → ℤ), IsFigure p V (4 * m) := by
  rw [figure_iff]; rintro ⟨Z, h⟩
  obtain ⟨t, ht⟩ := size (Fintype.card_fin _) h
  exact hm t ht

/-- `k = 5, 7, 11, 13, 15, 17` are impossible. -/
theorem small (m : ℕ) (hm : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8) :
    ¬ ∃ (p : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1))) (V : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1)) → ℤ), IsFigure p V (4 * m) := by
  refine no_figure m fun t ht => ?_
  have : t < 3 := by by_contra q; have : 3 * 3 ≤ t * t := Nat.mul_le_mul (by omega) (by omega); omega
  interval_cases t <;> omega

/-- The statement is not empty: the tournament of order 3. -/
theorem three : IsTournament (fun i j : Fin 3 => if j = i + 1 then (1 : ℤ) else 0) (1 : ℕ) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## The coloring -/
/-- **Recipe G:** a tournament of order `k = 2m+1 ≥ 3` gives a coloring of `4k` points without a one-colored `K_{2,k+1}`. -/
theorem tournament_lower {Z : α → α → ℤ} (m : ℕ) (m1 : 1 ≤ m) (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m) :
    ¬ Forces (2 * m + 1 + 1) (2 * m + 1 + 1) ((α × Bool) ⊕ (α × Bool)) := by
  have f := figure_of_tournament hα h
  let U : α × Bool → α × Bool → ℤ := fun x y => if x.1 = y.1 then (if x.2 = y.2 then 1 else -1) else 0
  have UU (x y) : ∑ z, U x z * U y z = if x.1 = y.1 then (if x.2 = y.2 then 2 else -2) else 0 := by
    obtain ⟨i, b⟩ := x; obtain ⟨j, d⟩ := y
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · by_cases e : i = j
      · subst e; cases b <;> cases d <;> simp [U]
      · have : ¬ j = i := fun q => e q.symm
        simp [U, e, this]
    · intro l _ hl; have : ¬ i = l := fun q => hl q.symm
      simp [U, this]
    · intro q; exact absurd (mem_univ _) q
  have cs (x y) : (x.1 = y.1 ∧ fig Z x y = 0 ∧ (U x y = 1 ∨ U x y = -1)) ∨ (U x y = 0 ∧ (fig Z x y = 1 ∨ fig Z x y = -1)) := by
    obtain ⟨i, b⟩ := x; obtain ⟨j, d⟩ := y
    by_cases e : i = j
    · subst e; refine .inl ⟨rfl, same f i b d, ?_⟩; cases b <;> cases d <;> simp [U]
    · exact .inr ⟨by simp [U, e], sgn f fun q => e q.symm⟩
  refine two_blocks (2 * m + 1) (by rw [Fintype.card_prod, Fintype.card_bool, hα]; ring) U (fig Z) ?_ f.symm ?_ ?_ ?_ ?_ ?_
  · intro x y; simp only [U, eq_comm]
  · intro x y; rcases cs x y with ⟨_, a, b | b⟩ | ⟨a, b | b⟩ <;> simp [a, b]
  · intro x y; rcases cs x y with ⟨_, a, b | b⟩ | ⟨a, b | b⟩ <;> simp [a, b]
  · rintro ⟨i, b⟩
    rw [Fintype.sum_prod_type, sum_eq_single i]
    · cases b <;> simp [U]
    · intro l _ hl; have : ¬ i = l := fun q => hl q.symm
      simp [U, this]
    · intro q; exact absurd (mem_univ _) q
  · rintro ⟨i, b⟩ ⟨j, d⟩ ne
    rw [UU, f.sq, if_neg ne]
    by_cases e : i = j
    · subst e; have : ¬ b = d := fun q => ne (by rw [q])
      simp [this]
    · simp [e]
  · rintro ⟨i, b⟩ ⟨j, d⟩
    rw [UU, f.sq]
    have : (1 : ℤ) ≤ m := by exact_mod_cast m1
    by_cases e : i = j
    · subst e; by_cases w : b = d
      · subst w; simp; linarith
      · simp [w]
    · simp [e]

/-- Exact value when a prime `3 mod 4` divides `4k+1` exactly once. -/
theorem tournament_exact {Z : α → α → ℤ} (m p q : ℕ) (m1 : 1 ≤ m) (hα : Fintype.card α = 2 * m + 1) (h : IsTournament Z m)
    (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * (2 * m + 1) + 1 = p * q) (hq : ¬ p ∣ q) :
    Ramsey (2 * m + 1 + 1) (2 * m + 1 + 1) (4 * (2 * m + 1) + 1) :=
  exact_of_lower (2 * m + 1) p q (by simp [hα]; ring) (tournament_lower m m1 hα h) (by omega) pp p3 hp hq

end K2nRamsey
#print axioms K2nRamsey.figure_iff
#print axioms K2nRamsey.size
#print axioms K2nRamsey.small
#print axioms K2nRamsey.three
#print axioms K2nRamsey.tournament_exact
