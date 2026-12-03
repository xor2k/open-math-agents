import OMAStatements.S_mo_234932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have hlin : (T : E →L[ℝ] E) (∑ i ∈ S, c i • v i) = ∑ i ∈ S, c i • T (v i) := by
    simp [map_sum, map_smul]
  constructor
  · have h1 : ∑ i ∈ S, c i • v i = (T.symm : E →L[ℝ] E) (∑ i ∈ S, c i • T (v i)) := by
      rw [← hlin]
      simp
    rw [h1]
    exact ContinuousLinearMap.le_opNorm (T.symm : E →L[ℝ] E) _
  · rw [← hlin]
    exact ContinuousLinearMap.le_opNorm (T : E →L[ℝ] E) _
