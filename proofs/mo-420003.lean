import OMAStatements.S_mo_420003
import Mathlib

open OMA.S_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  classical
  intro F
  by_contra h
  have hF : Function.Injective F := by
    intro x y hxy
    by_contra hne
    exact h ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, hxy, sub_self]⟩
  have hdim : Module.finrank ℂ (Fin 3 → ℂ) ≤ Module.finrank ℂ (Fin 2 → ℂ) := by
    first
    | exact LinearMap.finrank_le_finrank_of_injective F hF
    | exact LinearMap.finrank_le_finrank_of_injective hF
    | exact?
  have hle : (3 : ℕ) ≤ 2 := by
    first
    | simpa using hdim
    | simpa [Module.finrank_pi] using hdim
    | simpa only [Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin 3)),
        Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin 2)),
        Fintype.card_fin] using hdim
  omega
