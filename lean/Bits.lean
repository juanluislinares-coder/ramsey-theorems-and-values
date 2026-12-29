import Ruedas
set_option maxRecDepth 8192
open Finset BigOperators

/-! # Colorings written in binary
A sign matrix of side `n` is one natural number `W`: row `i` is the block of bits `i * n, ..., i * n + n - 1`,
and entry `(i, j)` is `1` if bit `j` of that row is set and `-1` otherwise. The three conditions of
`lower_of_matrix` (symmetric, zero row sums, nonpositive row products) become statements about counting
the ones of a row or of the exclusive or of two rows, which the kernel decides. Ticket. -/
namespace K2nRamsey

/-- Number of ones among the first `m` bits of `w`. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, w => w % 2 + popc m (w / 2)

theorem sum_popc (m : ℕ) : ∀ w : ℕ,
    ∑ z : Fin m, (if Nat.testBit w z then (1 : ℤ) else -1) = 2 * (popc m w : ℤ) - (m : ℤ) := by
  induction m with
  | zero => intro w; simp [popc]
  | succ m ih =>
    intro w
    rw [Fin.sum_univ_succ]
    have : ∀ z : Fin m, Nat.testBit w (z.succ : ℕ) = Nat.testBit (w / 2) z := fun z => by
      simp [Fin.val_succ, Nat.testBit_succ]
    simp only [this, ih]
    simp only [Fin.val_zero, Nat.testBit_zero, popc, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> push_cast <;> (try simp) <;> ring

/-- Row `i` of the matrix `W` of side `n`. -/
def rowOf (W n i : ℕ) : ℕ := (W >>> (i * n)) % 2 ^ n

/-- The sign matrix: `1` on the ones. -/
def sgn (W n : ℕ) (i j : Fin n) : ℤ := if Nat.testBit (rowOf W n i) j then 1 else -1

/-- A coloring of `4k` points without a one-colored `K_{2,k+1}`, checked by counting bits. -/
theorem lower_of_bits (k W : ℕ)
    (sym : ∀ i < 4 * k, ∀ j < i,
      Nat.testBit (rowOf W (4 * k) i) j = Nat.testBit (rowOf W (4 * k) j) i)
    (row : ∀ i < 4 * k, 2 * popc (4 * k) (rowOf W (4 * k) i) = 4 * k)
    (orth : ∀ i < 4 * k, ∀ j < i,
      4 * k ≤ 2 * popc (4 * k) (rowOf W (4 * k) i ^^^ rowOf W (4 * k) j)) :
    ¬ Forces (k + 1) (k + 1) (Fin (4 * k)) := by
  refine lower_of_matrix k (Fintype.card_fin _) (sgn W (4 * k)) ?_ ?_ ?_ ?_
  · intro x y; unfold sgn; split_ifs <;> simp
  · intro x y
    rcases Nat.lt_trichotomy x.1 y.1 with h | h | h
    · unfold sgn; rw [sym y.1 y.2 x.1 h]
    · have e : x = y := Fin.ext h
      subst e; rfl
    · unfold sgn; rw [sym x.1 x.2 y.1 h]
  · intro x
    have e : ∑ y, sgn W (4 * k) x y =
        2 * (popc (4 * k) (rowOf W (4 * k) x) : ℤ) - ((4 * k : ℕ) : ℤ) :=
      sum_popc (4 * k) (rowOf W (4 * k) x)
    have r := row x.1 x.2
    rw [e]; omega
  · intro x y hxy
    have key : ∀ z : Fin (4 * k), sgn W (4 * k) x z * sgn W (4 * k) y z =
        -(if Nat.testBit (rowOf W (4 * k) x ^^^ rowOf W (4 * k) y) z then (1 : ℤ) else -1) := by
      intro z; unfold sgn; rw [Nat.testBit_xor]
      cases Nat.testBit (rowOf W (4 * k) x) z <;> cases Nat.testBit (rowOf W (4 * k) y) z <;>
        first | rfl | simp
    have s := sum_popc (4 * k) (rowOf W (4 * k) x ^^^ rowOf W (4 * k) y)
    have t : ∑ z, sgn W (4 * k) x z * sgn W (4 * k) y z =
        -(2 * (popc (4 * k) (rowOf W (4 * k) x ^^^ rowOf W (4 * k) y) : ℤ) - ((4 * k : ℕ) : ℤ)) := by
      rw [← s, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun z _ => key z
    rw [t]
    rcases Nat.lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with h | h
    · have o := orth y.1 y.2 x.1 h
      rw [Nat.xor_comm] at o; omega
    · have o := orth x.1 x.2 y.1 h; omega

/-- The exact value, with the upper bound of Exoo, Harborth and Mengersen (`upper`). -/
theorem exact_of_bits (k p q W : ℕ) (h3 : 3 ≤ k) (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * k + 1 = p * q)
    (hq : ¬ p ∣ q)
    (sym : ∀ i < 4 * k, ∀ j < i,
      Nat.testBit (rowOf W (4 * k) i) j = Nat.testBit (rowOf W (4 * k) j) i)
    (row : ∀ i < 4 * k, 2 * popc (4 * k) (rowOf W (4 * k) i) = 4 * k)
    (orth : ∀ i < 4 * k, ∀ j < i,
      4 * k ≤ 2 * popc (4 * k) (rowOf W (4 * k) i ^^^ rowOf W (4 * k) j)) :
    Ramsey (k + 1) (k + 1) (4 * k + 1) := by
  refine ⟨upper k p q h3 pp p3 hp hq (Fintype.card_fin _), fun M hM => ?_⟩
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (Fin (4 * k)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact lower_of_bits k W sym row orth (Forces.mono f hM)
#print axioms exact_of_bits
end K2nRamsey
