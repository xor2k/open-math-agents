import OMAStatements.S_mo_220107

open OMA.S_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D hSum hSample
  let z : ℂ := Complex.exp ((Real.log 2 : ℂ) * Complex.I)
  change A + B * z = C + D * z at hSample
  have hLogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogBound : Real.log 2 ≤ (2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hLogLtPi : Real.log 2 < Real.pi := by
    linarith only [hLogBound, Real.pi_gt_three]
  have hSinPos : 0 < Real.sin (Real.log 2) :=
    Real.sin_pos_of_pos_of_lt_pi hLogPos hLogLtPi
  have hZIm : z.im = Real.sin (Real.log 2) :=
    Complex.exp_ofReal_mul_I_im (Real.log 2)
  have hz : z ≠ 1 := by
    intro heq
    have hIm : z.im = (1 : ℂ).im := congrArg Complex.im heq
    rw [hZIm, Complex.one_im] at hIm
    exact (ne_of_gt hSinPos) hIm
  have hProd : (B - D) * (z - 1) = 0 := by
    calc
      (B - D) * (z - 1) =
          ((A + B * z) - (C + D * z)) - ((A + B) - (C + D)) := by ring
      _ = 0 := by rw [hSample, hSum, sub_self, sub_self, sub_self]
  have hBD : B = D := by
    rcases mul_eq_zero.mp hProd with hDiff | hDiff
    · exact sub_eq_zero.mp hDiff
    · exact (hz (sub_eq_zero.mp hDiff)).elim
  rw [hBD] at hSum
  exact ⟨add_right_cancel hSum, hBD⟩
