import OMAStatements.S_mo_199464

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_199464.main := by
  intro p _ _ _ H b u
  calc
    ‖H (b • u) - b • H u‖ ≤ ‖H (b • u)‖ + ‖b • H u‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * (‖b‖ * ‖u‖) + ‖b‖ * (‖H‖ * ‖u‖) := by
      apply add_le_add
      · exact (H.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Lp.norm_smul_le (r := p) b u) (norm_nonneg H))
      · exact (Lp.norm_smul_le (r := p) b (H u)).trans
          (mul_le_mul_of_nonneg_left (H.le_opNorm u) (norm_nonneg b))
    _ = 2 * ‖H‖ * ‖b‖ * ‖u‖ := by ring
