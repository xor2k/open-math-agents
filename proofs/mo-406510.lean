import OMAStatements.S_mo_406510

open OMA.S_mo_406510
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  have h : (fun U : Matrix.unitaryGroup (Fin 1) ℂ =>
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖) = fun _ => (1 : ℝ) := by
    funext U
    let A : Matrix (Fin 1) (Fin 1) ℂ := U
    have hu : star A * A = 1 := U.property.1
    have hz : star (A 0 0) * A 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hu
    have hn := congrArg (fun z : ℂ => ‖z‖) hz
    simp only [norm_mul, norm_star, norm_one] at hn
    change ‖Matrix.trace A‖ = 1
    rw [Matrix.trace, Fin.sum_univ_one]
    change ‖A 0 0‖ = 1
    nlinarith [norm_nonneg (A 0 0)]
  rw [h]
  simp
