import OMAStatements.S_mo_449465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  intro d e
  refine ⟨⟨1, (2:ℚ) • 1, isUnit_one, ?_, by simp, ?_, ?_⟩, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
  · rw [smul_mul_assoc, mul_smul_comm]; simp
  · simp [d, e]
  · rintro ⟨a, b, h⟩
    have := congrFun (congrFun h 1) 0
    simp [d, e, OMA.S_mo_449465.gauge, OMA.S_mo_449465.mulT, Matrix.mul_apply, Fin.sum_univ_two] at this
