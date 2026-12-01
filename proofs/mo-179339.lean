import OMAStatements.S_mo_179339

open Set Real
open OMA.S_mo_179339

private theorem arctan_zygmundOne : ZygmundOne univ Real.arctan := by
  have lip : LipschitzWith 1 Real.arctan := by
    apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan
    intro x
    change ‖deriv Real.arctan x‖ ≤ (1 : ℝ)
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg x))
  refine ⟨lip.continuous.continuousOn, ⟨π / 2, ?_⟩, ⟨2, ?_⟩⟩
  · intro x _
    exact abs_le.mpr ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩
  · intro x h _ _ _ _
    have hp : |arctan (x + h) - arctan x| ≤ |h| := by
      simpa [Real.dist_eq] using lip.dist_le_mul (x + h) x
    have hm : |arctan (x - h) - arctan x| ≤ |h| := by
      simpa [Real.dist_eq, show x - h - x = -h by ring] using lip.dist_le_mul (x - h) x
    rw [show arctan (x + h) - 2 * arctan x + arctan (x - h) =
      (arctan (x + h) - arctan x) + (arctan (x - h) - arctan x) by ring]
    calc
      _ ≤ |arctan (x + h) - arctan x| + |arctan (x - h) - arctan x| := abs_add_le _ _
      _ ≤ 2 * |h| := by linarith only [hp, hm]

/-- The inverse of the bounded, Lipschitz arctangent on its full range is unbounded. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179339.main) := by
  intro h
  have mapsArctan : MapsTo Real.arctan univ (Ioo (-(π / 2)) (π / 2)) :=
    fun x _ => ⟨neg_pi_div_two_lt_arctan x, arctan_lt_pi_div_two x⟩
  have zygmundTan := h univ (Ioo (-(π / 2)) (π / 2)) Real.arctan Real.tan
    isOpen_univ isOpen_Ioo mapsArctan (fun _ _ => mem_univ _)
    (fun x _ => tan_arctan x) (fun _ hy => arctan_tan hy.1 hy.2)
    contDiff_arctan.contDiffOn (fun x _ => by rw [Real.deriv_arctan]; positivity)
    arctan_zygmundOne
  obtain ⟨M, hM⟩ := zygmundTan.2.1
  have bound := hM (arctan (M + 1)) (mapsArctan (mem_univ _))
  rw [tan_arctan] at bound
  linarith only [le_abs_self (M + 1), bound]
