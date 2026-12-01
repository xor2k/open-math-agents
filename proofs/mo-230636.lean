import OMAStatements.S_mo_230636

open OMA.S_mo_230636

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230636.main) := by
  intro h
  have hdet := (h 0 0 0 1 (identity 0 0) mem_connectedComponent).1
  have hneg : (extend 0 0 0 1 (identity 0 0).val).det = -1 := by
    simp [extend, Matrix.det_fromBlocks_zero₂₁]
  rw [hneg] at hdet
  norm_num at hdet
