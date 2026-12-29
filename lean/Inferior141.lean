import BaseLibro

/- Juan Luis Linares Oyarzún, 29 December 2026.
   The two lists were found by computer search. The definitions and the lemma "least"
   come from UnifiedCriterion.lean, DOI 10.5281/zenodo.25735839. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Libro141
open BookTheorem

def listaA : List ℕ := [1, 2, 3, 4, 6, 8, 12, 14, 17, 20, 21, 22, 23, 24, 29, 33, 34, 36, 37, 41, 46, 47, 48, 49, 50, 53, 56, 58, 62, 64, 66, 67, 68, 69]
def listaB : List ℕ := [0, 1, 3, 4, 5, 6, 7, 8, 12, 14, 16, 17, 21, 22, 29, 34, 35, 38, 40, 44, 45, 46, 48, 49, 52, 53, 55, 56, 62, 63, 65, 67, 68]
def opuestos (L : List ℕ) := ofList (L.map fun x => (70 - x) % 70)
def A := ofList listaA
def B := ofList listaB
def C := opuestos listaB

theorem tamanos : pop 70 A = 34 ∧ pop 70 B = 33 ∧ bit A (0 : ZMod 70) = false := by decide +kernel
theorem simetria : ∀ x : ZMod 70, bit A (-x) = bit A x := by decide +kernel
theorem vecinos : NbOk 70 A B C := by decide +kernel
theorem paginas : check 70 A B C 33 37 = true := by decide +kernel

theorem inferior (M : ℕ) (hM : Forces 33 37 (Fin M)) : 141 ≤ M :=
  least 70 A B C 33 37 141 rfl simetria vecinos paginas M hM

/-- Negative control. Change just the first residue of B from 0 to 2. -/
def alterada : List ℕ := 2 :: listaB.tail
theorem control : pop 70 (ofList alterada) = 33 ∧
    NbOk 70 A (ofList alterada) (opuestos alterada) ∧
    check 70 A (ofList alterada) (opuestos alterada) 33 37 = false := by decide +kernel

#print axioms inferior
#print axioms control
end Libro141
