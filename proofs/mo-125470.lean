import OMAStatements.S_mo_125470
import Mathlib

open OMA.S_mo_125470

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro h x y
    have hxy : MonoidAlgebra.of ℂ G (x * y) = MonoidAlgebra.of ℂ G (y * x) := by
      rw [map_mul, map_mul]
      exact h _ _
    exact MonoidAlgebra.of_injective hxy
  · intro h a b
    letI : CommMonoid G := { toMonoid := inferInstance, mul_comm := h }
    exact mul_comm a b
