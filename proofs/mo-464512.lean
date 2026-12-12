import OMAStatements.S_mo_464512
import Mathlib.Tactic.Abel

open OMA.S_mo_464512

theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  intro k A _ _ _ D₁ D₂ D₃ h₁ h₂
  unfold IsDerivation at h₁ h₂
  refine ⟨?_, sub_self _, ?_⟩
  · intro a b
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply, h₁, h₂,
      map_add, sub_mul, mul_sub]
    abel
  · apply LinearMap.ext
    intro a
    simp only [OMA.S_mo_464512.comm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub]
    abel
