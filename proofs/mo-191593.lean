import OMAStatements.S_mo_191593
import Mathlib

namespace MOLS10

def L : Fin 10 → Fin 10 → Fin 10 := fun i j => (![![5, 8, 9, 3, 0, 4, 1, 6, 2, 7], ![8, 5, 4, 9, 6, 7, 2, 3, 1, 0], ![2, 1, 5, 7, 8, 3, 6, 9, 0, 4], ![4, 2, 8, 1, 3, 5, 7, 0, 6, 9], ![0, 4, 1, 5, 9, 6, 3, 7, 8, 2], ![6, 9, 7, 4, 2, 8, 0, 1, 5, 3], ![9, 0, 3, 6, 4, 1, 8, 2, 7, 5], ![7, 6, 2, 8, 5, 0, 9, 4, 3, 1], ![1, 3, 0, 2, 7, 9, 5, 8, 4, 6], ![3, 7, 6, 0, 1, 2, 4, 5, 9, 8]] : Fin 10 → Fin 10 → Fin 10) i j

def M : Fin 10 → Fin 10 → Fin 10 := fun i j => (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![9, 7, 1, 5, 6, 8, 3, 2, 4, 0], ![7, 0, 3, 6, 5, 4, 8, 9, 1, 2], ![6, 5, 4, 9, 0, 1, 7, 8, 2, 3], ![2, 3, 8, 4, 7, 0, 9, 5, 6, 1], ![3, 4, 0, 8, 2, 7, 5, 1, 9, 6], ![8, 6, 7, 1, 9, 2, 0, 4, 3, 5], ![4, 9, 6, 2, 8, 3, 1, 0, 5, 7], ![5, 8, 9, 0, 1, 6, 2, 3, 7, 4], ![1, 2, 5, 7, 3, 9, 4, 6, 0, 8]] : Fin 10 → Fin 10 → Fin 10) i j

def IR : Fin 10 → Fin 10 → Fin 10 := fun i j => (![![1, 2, 4, 7, 0, 5, 6, 9, 3, 8], ![2, 5, 6, 9, 1, 8, 0, 7, 4, 3], ![8, 4, 5, 1, 6, 3, 7, 2, 0, 9], ![3, 9, 1, 0, 2, 7, 5, 6, 8, 4], ![7, 1, 2, 4, 9, 0, 3, 8, 5, 6], ![0, 3, 8, 2, 4, 6, 9, 1, 7, 5], ![4, 6, 3, 5, 8, 9, 1, 0, 2, 7], ![5, 8, 9, 6, 7, 4, 2, 3, 1, 0], ![6, 0, 7, 8, 3, 2, 4, 5, 9, 1], ![9, 7, 0, 3, 5, 1, 8, 4, 6, 2]] : Fin 10 → Fin 10 → Fin 10) i j

def IC : Fin 10 → Fin 10 → Fin 10 := fun i j => (![![9, 8, 0, 5, 4, 6, 1, 3, 7, 2], ![1, 7, 5, 4, 8, 0, 6, 9, 2, 3], ![3, 9, 4, 6, 7, 1, 2, 0, 8, 5], ![4, 0, 7, 3, 5, 8, 9, 2, 1, 6], ![7, 2, 9, 1, 6, 5, 0, 8, 3, 4], ![0, 5, 6, 2, 3, 9, 7, 1, 4, 8], ![5, 3, 8, 0, 9, 2, 4, 7, 6, 1], ![2, 4, 1, 8, 0, 7, 3, 6, 5, 9], ![6, 1, 3, 7, 2, 4, 8, 5, 9, 0], ![8, 6, 2, 9, 1, 3, 5, 4, 0, 7]] : Fin 10 → Fin 10 → Fin 10) i j

theorem inv_ok : ∀ i j : Fin 10, IR (L i j) (M i j) = i ∧ IC (L i j) (M i j) = j := by decide

theorem rowL : ∀ i : Fin 10, ∀ j k : Fin 10, L i j = L i k → j = k := by decide
theorem colL : ∀ j : Fin 10, ∀ i k : Fin 10, L i j = L k j → i = k := by decide
theorem rowM : ∀ i : Fin 10, ∀ j k : Fin 10, M i j = M i k → j = k := by decide
theorem colM : ∀ j : Fin 10, ∀ i k : Fin 10, M i j = M k j → i = k := by decide

end MOLS10

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨MOLS10.L, MOLS10.M, ⟨fun i => fun j k h => MOLS10.rowL i j k h, fun j => fun i k h => MOLS10.colL j i k h⟩,
    ⟨fun i => fun j k h => MOLS10.rowM i j k h, fun j => fun i k h => MOLS10.colM j i k h⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  have h1 := MOLS10.inv_ok a b
  have h2 := MOLS10.inv_ok c d
  rw [h.1, h.2] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

