import OMAStatements.S_mo_359383

open MeasureTheory OMA.S_mo_359383

/-- In the time-space decomposition in Leo Monasseingeon's MathOverflow comment,
taking the time coordinate alone gives the constant energy density `-1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_359383.main := by
  intro Ω _ _ hpos hfinite hnonneg
  have htime (x : Space) : coordDeriv (fun y : Space => y 0) 0 x = 1 := by
    simp only [coordDeriv, Function.update_self, deriv_id'']
  have hspace (i : Fin 3) (x : Space) :
      coordDeriv (fun y : Space => y 0) i.succ x = 0 := by
    simp [coordDeriv, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  have henergy : energy Ω (fun x : Space => x 0) = -(volume Ω).toReal := by
    simp [energy, htime, hspace, Measure.real]
  have hnegative : energy Ω (fun x : Space => x 0) < 0 := by
    rw [henergy]
    exact neg_neg_of_pos (ENNReal.toReal_pos hpos.ne' hfinite.ne)
  have hsmooth : ContDiff ℝ ⊤ (fun x : Space => x 0) := contDiff_apply ℝ ℝ 0
  exact hnegative.not_ge (hnonneg _ hsmooth)
