import OMAStatements.S_mo_409690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  have inj : Module.Injective ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    (Module.Baer.of_divisible (AddCircle (1 : ℚ))).injective
  refine ⟨inj, ?_⟩
  intro A B _ _ f hf g
  obtain ⟨h, hh⟩ := Module.Injective.out f hf g
  exact ⟨h, LinearMap.ext hh⟩
