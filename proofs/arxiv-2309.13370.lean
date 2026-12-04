import OMAStatements.S_arxiv_2309_13370

open OMA.S_arxiv_2309_13370
open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13370.main := by
  intro M h
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hAdj : M.det • M⁻¹ = M.adjugate := by
    rw [Matrix.nonsing_inv_apply M hu, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
      smul_smul, mul_inv_cancel₀ h, one_smul]
  funext i
  calc
    _ = M.adjugate 2 i := by
      simpa using congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 2 i) hAdj
    _ = _ := by
      rw [Matrix.adjugate_apply]
      fin_cases i <;>
        simp [Matrix.det_fin_three, Matrix.updateRow_apply, crossProduct] <;> ring
