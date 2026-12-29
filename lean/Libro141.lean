import Inferior141
import TruthMines.BookRamsey.GapFour

/- Juan Luis Linares Oyarzún · S1N.
   The upper bound is due to Truth Mines, PR 249. This file translates
   its monochromatic page count into the published BookTheorem definition.
   No parity assumption on the larger book is needed here. -/
namespace Libro141
open BookTheorem

theorem superior_general (a : ℕ) (ha : a ≠ 66) :
    Forces a (a + 4) (Fin (4 * a + 9)) := by
  intro r hr
  let G : TruthMines.BookRamsey.Colouring (Fin (4 * a + 9)) := ⟨r, hr⟩
  obtain ⟨x, y, hxy, hp⟩ :=
    TruthMines.BookRamsey.gap_four G (a := a) (Fintype.card_fin _) ha
  change (if r x y then a else a + 4) ≤ pagesOf (r x y) r x y at hp
  refine ⟨x, y, hxy, ?_⟩
  cases hc : r x y with
  | false =>
    rw [hc] at hp
    exact Or.inr ⟨rfl, hp⟩
  | true =>
    rw [hc] at hp
    exact Or.inl ⟨rfl, hp⟩

theorem superior : Forces 33 37 (Fin 141) := superior_general 33 (by decide)

theorem ramsey_B33_B37_eq_141 : BookRamsey 33 37 141 :=
  ⟨superior, fun M hM => inferior M hM⟩

#print axioms superior
#print axioms ramsey_B33_B37_eq_141
end Libro141
