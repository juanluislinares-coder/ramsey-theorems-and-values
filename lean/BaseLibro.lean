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

/-- A list of residues as a binary number: bit `x` is set iff `x` is in the list. -/
def ofList (l : List ℕ) : ℕ := l.foldl (fun t x => t ||| (1 <<< x)) 0
end BookTheorem
