import OMAStatements.S_mo_350368

open Filter OMA.S_mo_350368

private theorem frequency_le_norm {x : ℝ} (hx : 0 < x) (t : ℝ) :
    2 * Real.pi * |t| / x ≤ ‖parameter x t‖ := by
  simpa [parameter, abs_div, abs_of_pos hx, abs_mul, abs_of_pos Real.pi_pos] using
    Complex.abs_im_le_norm (parameter x t)

private theorem sector_bound {α : ℝ} (hα : 0 ≤ α) (hαlt : α < Real.pi / 2)
    {x t : ℝ} (hx : 0 < x) (harg : |(parameter x t).arg| ≤ α) :
    |t| ≤ 1 / (2 * Real.pi * Real.cos α) := by
  have hTwoPi : 0 < 2 * Real.pi := by positivity
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαlt⟩
  have hcosArg : Real.cos α ≤ Real.cos (parameter x t).arg := by
    rw [← Real.cos_abs (parameter x t).arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  -- In the sector, the real part is at least the norm times cos α.
  have hscaled : (|t| * (2 * Real.pi * Real.cos α)) / x ≤ 1 / x := by
    calc
      _ = (2 * Real.pi * |t| / x) * Real.cos α := by ring
      _ ≤ ‖parameter x t‖ * Real.cos α :=
        mul_le_mul_of_nonneg_right (frequency_le_norm hx t) hcos.le
      _ ≤ ‖parameter x t‖ * Real.cos (parameter x t).arg :=
        mul_le_mul_of_nonneg_left hcosArg (norm_nonneg _)
      _ = 1 / x := Complex.norm_mul_cos_arg (parameter x t)
  exact (le_div_iff₀ (mul_pos hTwoPi hcos)).2 ((div_le_div_iff_of_pos_right hx).1 hscaled)

theorem OMA.solution : type_of% @OMA.S_mo_350368.main := by
  refine ⟨fun α hα hαlt x t hx harg => sector_bound hα hαlt hx harg, ?_⟩
  intro α hα hαlt
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (1 / (2 * Real.pi * Real.cos α))] with x hx hlarge
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hx]
    linarith
  · rw [← abs_of_pos hx] at hlarge
    exact lt_of_not_ge fun harg => hlarge.not_ge (sector_bound hα hαlt hx harg)
  · simpa only [abs_of_pos hx, mul_div_cancel_right₀ _ hx.ne'] using frequency_le_norm hx x
