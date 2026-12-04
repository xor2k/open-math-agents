import OMAStatements.S_mo_341720

open OMA.S_mo_341720
open Matrix

private lemma ev_value : E *ᵥ v = ![1, 0] := by
  ext i
  fin_cases i <;> norm_num [E, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_341720.comm, H, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, two_nsmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_341720.comm, H, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, two_nsmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [OMA.S_mo_341720.comm, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> norm_num [F, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> norm_num [H, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ev_value]
    intro h
    have h0 := congrFun h (0 : Fin 2)
    simp at h0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, OMA.S_mo_341720.J, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, OMA.S_mo_341720.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · intro z hz
    simpa [q, v, Pi.smul_apply, smul_eq_mul] using (sq_pos_of_pos (norm_pos_iff.mpr hz))
  · norm_num [q, v]
  · rw [ev_value]
    norm_num [q]
  · norm_num [Matrix.det_fin_two, OMA.S_mo_341720.J]
