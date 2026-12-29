import Ruedas
set_option maxHeartbeats 3000000
open Finset BigOperators

/-! # Two sequences with complementary supports
`two_blocks` is the common principle of `Mixta.lean`, copied here. `supports_lower` is Theorem F:
over an abelian group of order `k`, `U = [[A, B], [B*, -A]]` and `V = [[P, Q], [Q*, -P]]`, with `A, P` even, and `A, P` (and `B, Q`) of
values `0, ±1` with complementary supports. -/
namespace K2nRamsey

theorem two_blocks {W : Type} [Fintype W] [DecidableEq W] (k : ℕ) (hk : Fintype.card W = 2 * k) (U V : W → W → ℤ)
    (us : ∀ x y, U x y = U y x) (vs : ∀ x y, V x y = V y x)
    (p : ∀ x y, U x y + V x y = 1 ∨ U x y + V x y = -1) (m : ∀ x y, U x y - V x y = 1 ∨ U x y - V x y = -1)
    (u0 : ∀ x, ∑ y, U x y = 0) (le : ∀ x y, x ≠ y → ∑ z, U x z * U y z + ∑ z, V x z * V y z ≤ 0)
    (ge : ∀ x y, ∑ z, U x z * U y z ≤ ∑ z, V x z * V y z) : ¬ Forces (k + 1) (k + 1) (W ⊕ W) := by
  have a (x y) : ∑ z, (U x z + V x z) * (U y z + V y z) + ∑ z, (U x z - V x z) * (U y z - V y z) =
      2 * (∑ z, U x z * U y z + ∑ z, V x z * V y z) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun z _ => by ring
  have b (x y) : ∑ z, (U x z + V x z) * (U y z - V y z) + ∑ z, (U x z - V x z) * (U y z + V y z) =
      2 * (∑ z, U x z * U y z - ∑ z, V x z * V y z) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun z _ => by ring
  have b' (x y) : ∑ z, (U x z - V x z) * (U y z + V y z) + ∑ z, (U x z + V x z) * (U y z - V y z) =
      2 * (∑ z, U x z * U y z - ∑ z, V x z * V y z) := by rw [add_comm, b]
  have a' (x y) : ∑ z, (U x z - V x z) * (U y z - V y z) + ∑ z, (U x z + V x z) * (U y z + V y z) =
      2 * (∑ z, U x z * U y z + ∑ z, V x z * V y z) := by rw [add_comm, a]
  refine lower_of_matrix k (by simp [hk]; ring)
    (fun x y => match x, y with
      | .inl x, .inl y => U x y + V x y
      | .inl x, .inr y => U x y - V x y
      | .inr x, .inl y => U x y - V x y
      | .inr x, .inr y => U x y + V x y) ?_ ?_ ?_ ?_
  · rintro (x | x) (y | y) <;> first | exact p x y | exact m x y
  · rintro (x | x) (y | y) <;> simp only [us x y, vs x y]
  · rintro (x | x) <;> simp only [Fintype.sum_sum_type, sum_add_distrib, sum_sub_distrib, u0] <;> ring
  · rintro (x | x) (y | y) h <;> simp only [Fintype.sum_sum_type]
    · rw [a]; have := le x y (fun e => h (by rw [e])); linarith
    · rw [b]; have := ge x y; linarith
    · rw [b']; have := ge x y; linarith
    · rw [a']; have := le x y (fun e => h (by rw [e])); linarith

section Supports
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The array `[[A, B], [B*, -A]]`. -/
def arr (A B : G → ℤ) : G ⊕ G → G ⊕ G → ℤ
  | .inl x, .inl y => A (y - x)
  | .inl x, .inr y => B (y - x)
  | .inr x, .inl y => B (x - y)
  | .inr x, .inr y => - A (y - x)

/-- Its square: `A² + BB*` on the two diagonal blocks, zero on the other two. -/
def sq (A B : G → ℤ) : G ⊕ G → G ⊕ G → ℤ
  | .inl x, .inl y => corr A A (x - y) + corr B B (x - y)
  | .inr x, .inr y => corr A A (x - y) + corr B B (x - y)
  | _, _ => 0

theorem arr_symm (A B : G → ℤ) (e : ∀ x, A (-x) = A x) (x y : G ⊕ G) : arr A B x y = arr A B y x := by
  have h (x y : G) : A (y - x) = A (x - y) := by rw [← e (x - y), neg_sub]
  rcases x with x | x <;> rcases y with y | y <;> simp only [arr, h x y]

theorem arr_sq (A B : G → ℤ) (e : ∀ x, A (-x) = A x) (x y : G ⊕ G) : ∑ z, arr A B x z * arr A B y z = sq A B x y := by
  have h (x y : G) : A (y - x) = A (x - y) := by rw [← e (x - y), neg_sub]
  have pp (f g : G → ℤ) (x y : G) : ∑ z, f (z - x) * g (z - y) = corr f g (x - y) := by
    have := sum_pp f g (-x) (-y); simp only [← sub_eq_add_neg] at this; rw [this]; congr 1; abel
  have pm (f g : G → ℤ) (x y : G) : ∑ z, f (z - x) * g (y - z) = conv f g (y - x) := by
    have := sum_pm f g (-x) y; simp only [← sub_eq_add_neg] at this; rw [this]; congr 1; abel
  have mm (f : G → ℤ) (x y : G) : ∑ z, f (x - z) * f (y - z) = corr f f (x - y) := by
    rw [sum_mm, corr_swap, neg_sub]
  rcases x with x | x <;> rcases y with y | y <;> simp only [arr, sq, Fintype.sum_sum_type]
  · rw [pp, pp]
  · rw [pm]
    have : ∑ z, B (z - x) * - A (z - y) = - conv A B (y - x) := by
      rw [conv_comm, ← pm, ← sum_neg_distrib]; exact sum_congr rfl fun z _ => by rw [h y z]; ring
    rw [this]; ring
  · have a1 : ∑ z, B (x - z) * A (z - y) = conv A B (x - y) := by
      rw [← pm]; exact sum_congr rfl fun z _ => by ring
    have a2 : ∑ z, - A (z - x) * B (z - y) = - conv A B (x - y) := by
      rw [conv_comm, ← pm, ← sum_neg_distrib]; exact sum_congr rfl fun z _ => by rw [h x z]; ring
    rw [a1, a2]; ring
  · have : ∑ z, - A (z - x) * - A (z - y) = corr A A (x - y) := by
      rw [← pp]; exact sum_congr rfl fun z _ => by ring
    rw [mm, this]; ring

variable [DecidableEq G]

/-- **Recipe F.** -/
theorem supports_lower (k : ℕ) (hk : Fintype.card G = k) (A B P Q : G → ℤ)
    (ea : ∀ x, A (-x) = A x) (ep : ∀ x, P (-x) = P x)
    (h1 : ∀ x, (A x + P x = 1 ∨ A x + P x = -1) ∧ (A x - P x = 1 ∨ A x - P x = -1))
    (h2 : ∀ x, (B x + Q x = 1 ∨ B x + Q x = -1) ∧ (B x - Q x = 1 ∨ B x - Q x = -1))
    (a0 : ∑ x, A x = 0) (b0 : ∑ x, B x = 0)
    (le : ∀ j, j ≠ 0 → corr A A j + corr B B j + (corr P P j + corr Q Q j) ≤ 0)
    (ge : ∀ j, corr A A j + corr B B j ≤ corr P P j + corr Q Q j) :
    ¬ Forces (k + 1) (k + 1) ((G ⊕ G) ⊕ (G ⊕ G)) := by
  have s1 (f : G → ℤ) (x : G) : ∑ y, f (y - x) = ∑ y, f y := Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by simp
  have s2 (f : G → ℤ) (x : G) : ∑ y, f (x - y) = ∑ y, f y := Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => by simp
  refine two_blocks k (by simp [hk]; ring) (arr A B) (arr P Q) (arr_symm A B ea) (arr_symm P Q ep) ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) (y | y) <;> simp only [arr]
    · exact (h1 _).1
    · exact (h2 _).1
    · exact (h2 _).1
    · rcases (h1 (y - x)).1 with h | h
      · right; linarith
      · left; linarith
  · rintro (x | x) (y | y) <;> simp only [arr]
    · exact (h1 _).2
    · exact (h2 _).2
    · exact (h2 _).2
    · rcases (h1 (y - x)).2 with h | h
      · right; linarith
      · left; linarith
  · rintro (x | x) <;> simp only [arr, Fintype.sum_sum_type, sum_neg_distrib, s1, s2, a0, b0] <;> ring
  · intro x y h
    rw [arr_sq A B ea, arr_sq P Q ep]
    rcases x with x | x <;> rcases y with y | y <;> simp only [sq]
    · exact le _ (sub_ne_zero.2 fun e => h (by rw [e]))
    · norm_num
    · norm_num
    · exact le _ (sub_ne_zero.2 fun e => h (by rw [e]))
  · intro x y
    rw [arr_sq A B ea, arr_sq P Q ep]
    rcases x with x | x <;> rcases y with y | y <;> simp only [sq] <;> first | exact ge _ | exact le_refl _
/-- The conditions of recipe F in one statement. -/
def Good (A B P Q : G → ℤ) : Prop :=
  (∀ x, A (-x) = A x ∧ P (-x) = P x) ∧
  (∀ x, (A x + P x = 1 ∨ A x + P x = -1) ∧ (A x - P x = 1 ∨ A x - P x = -1)) ∧
  (∀ x, (B x + Q x = 1 ∨ B x + Q x = -1) ∧ (B x - Q x = 1 ∨ B x - Q x = -1)) ∧
  ∑ x, A x = 0 ∧ ∑ x, B x = 0 ∧
  ∀ j, (j ≠ 0 → corr A A j + corr B B j + (corr P P j + corr Q Q j) ≤ 0) ∧
    corr A A j + corr B B j ≤ corr P P j + corr Q Q j

theorem Good.lower {A B P Q : G → ℤ} (g : Good A B P Q) (k : ℕ) (hk : Fintype.card G = k) :
    ¬ Forces (k + 1) (k + 1) (Fin (4 * k)) := fun h => by
  obtain ⟨e, h1, h2, a0, b0, c⟩ := g
  have c' : Fintype.card (Fin (4 * k)) ≤ Fintype.card ((G ⊕ G) ⊕ (G ⊕ G)) := by simp [hk]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c'
  exact supports_lower k hk A B P Q (fun x => (e x).1) (fun x => (e x).2) h1 h2 a0 b0 (fun j => (c j).1) (fun j => (c j).2)
    (Forces.mono f h)

/-- The exact value, with the upper bound of Exoo, Harborth and Mengersen (`upper`). -/
theorem Good.exact {A B P Q : G → ℤ} (g : Good A B P Q) (k p q : ℕ) (hk : Fintype.card G = k) (h3 : 3 ≤ k)
    (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * k + 1 = p * q) (hq : ¬ p ∣ q) : Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  refine ⟨upper k p q h3 pp p3 hp hq (Fintype.card_fin _), fun M hM => ?_⟩
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (Fin (4 * k)) := by simp only [Fintype.card_fin]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact g.lower k hk (Forces.mono f hM)
end Supports

/-- A sequence of values `0, ±1` written with two numbers: the places of `1` and the places of `-1`. -/
def tr {m : ℕ} (a b : ℕ) (x : ZMod m) : ℤ :=
  (if Nat.testBit a x.val then 1 else 0) - (if Nat.testBit b x.val then 1 else 0)

#print axioms two_blocks
#print axioms supports_lower
#print axioms Good.lower
#print axioms Good.exact
end K2nRamsey
