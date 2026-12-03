import OMAStatements.S_mo_172463

open OMA.S_mo_172463

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  constructor
  · intro a
    dsimp only
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div] <;>
      ring
  · have hDen : Continuous (fun a : ℝ => 1 + a ^ 2) :=
      continuous_const.add (continuous_id.pow 2)
    have hDiv : ContinuousAt (fun a : ℝ => a / (1 + a ^ 2)) 0 := by
      refine continuous_id.continuousAt.div hDen.continuousAt ?_
      norm_num
    have hPow : ContinuousAt (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) 0 :=
      hDiv.pow 2
    simpa [ContinuousAt] using hPow
