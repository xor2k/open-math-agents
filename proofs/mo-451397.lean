import OMAStatements.S_mo_451397
open OMA.S_mo_451397
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_451397.main := by
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨Real.pi, 1, Real.sin, Real.pi_pos, zero_lt_one, Real.contDiff_sin,
    Real.sin_zero, Real.sin_pi, ?_, ?_, ?_⟩
  · refine ⟨Real.pi / 2, ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · rw [Real.sin_pi_div_two]
      exact one_ne_zero
  · intro x hx
    rw [Real.deriv_sin, Real.deriv_cos, neg_neg, one_mul]
  · intro α hα h
    by_contra hn
    have hα₁ : 1 ≤ α := le_of_not_gt hn
    have hs : Ioc (0 : ℝ) 1 ⊆ Ioo 0 Real.pi := by
      intro x hx
      exact ⟨hx.1, hx.2.trans_lt hπ⟩
    have hInv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) volume := by
      refine (h.mono_set hs).mono' measurable_id.inv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt hπ)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.1.le), ← Real.rpow_neg_one]
      calc
        x ^ (-(1 : ℝ)) ≤ x ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
        _ ≤ |Real.sin x| ^ (-α) := by
          rw [abs_of_pos hsin]
          exact Real.rpow_le_rpow_of_nonpos hsin (Real.sin_le hx.1.le) (by linarith)
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1)).2 hInv
    rcases intervalIntegrable_inv_iff.mp hi with he | hm
    · norm_num at he
    · exact hm (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ⟨le_rfl, zero_le_one⟩)
