import OMAStatements.S_mo_103275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103275.main := by
  intro w hw
  refine ⟨by simp [OMA.S_mo_103275.solution], fun t ht => ?_⟩
  unfold OMA.S_mo_103275.solution
  refine mul_pos (Real.exp_pos _) ?_
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    fun_prop
  · intro x _; exact Real.exp_pos _
  · exact ht
