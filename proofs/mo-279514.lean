import OMAStatements.S_mo_279514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_279514.F]; ring
  · simp only [OMA.S_mo_279514.F]
    constructor <;> intro h <;> linear_combination h
  · simp only [OMA.S_mo_279514.F]
    have : (fun v : ℂ => 2*v-3*y + 0*(v^2-3*y^2) - 0^2*y^3 + a*v*y*0 - 1) = fun v => 2*v + (-3*y-1) := by
      funext v; ring
    rw [this]
    simp
