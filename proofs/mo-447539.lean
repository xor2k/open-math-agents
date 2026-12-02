import OMAStatements.S_mo_447539

open MeasureTheory
open OMA.S_mo_447539 (potential)

theorem OMA.solution : type_of% @OMA.S_mo_447539.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y m hxy hx hy hboundary
    have horder : x + m ≤ y + m := add_le_add hxy le_rfl
    have hboundary' : x + m = 0 ∨ y + m = 1 := by
      rcases hboundary with (hx' | hx') | (hy' | hy')
      · exact Or.inl hx'
      · exact Or.inr (le_antisymm hy.2 (hx' ▸ horder))
      · exact Or.inl (le_antisymm (hy' ▸ horder) hx.1)
      · exact Or.inr hy'
    rcases hboundary' with hx' | hy'
    · exact Or.inl ⟨hx', by linarith only [hx']⟩
    · exact Or.inr ⟨hy', by linarith only [hy']⟩
  · intro p a b hab hp hlogInt hpInt
    refine ⟨intervalIntegral.integral_nonneg hab ?_,
      intervalIntegral.integral_mono_on hab hlogInt hpInt ?_⟩
    · intro t ht
      exact add_nonneg zero_le_one (Real.log_nonneg (hp t ht))
    · intro t ht
      have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hp t ht))
      linarith only [hlog]
  · intro Ω _ μ _ Cx Cy clock start step δ hδ hCx hCy hclockInt hstartInt hcrossInt
      hstepInt hstart hfinish hcross hclock hcost
    have hstart_bound : (∫ ω, potential (start ω) ∂μ) ≤ potential δ := by
      calc
        _ ≤ ∫ _ : Ω, potential δ ∂μ := by
          refine integral_mono_ae hstartInt (integrable_const _) ?_
          filter_upwards [hstart] with ω hs
          rcases hs with hs | hs | hs
          · simpa [hs, potential] using mul_nonneg hδ.1 (sub_nonneg.mpr hδ.2)
          · simp [hs]
          · rw [hs]
            exact le_of_eq (by unfold potential; ring)
        _ = _ := by simp
    -- Expand the nonnegative terminal potential and average out the cross term.
    have hstep_bound : (∫ ω, (step ω) ^ 2 ∂μ) ≤ ∫ ω, potential (start ω) ∂μ := by
      calc
        _ ≤ ∫ ω, (potential (start ω) - (2 * start ω - 1) * step ω) ∂μ := by
          refine integral_mono_ae hstepInt (hstartInt.sub hcrossInt) ?_
          filter_upwards [hfinish] with ω hω
          have hnonneg : 0 ≤ potential (start ω + step ω) :=
            mul_nonneg hω.1 (sub_nonneg.mpr hω.2)
          calc
            _ ≤ potential (start ω + step ω) + (step ω) ^ 2 := le_add_of_nonneg_left hnonneg
            _ = _ := by unfold potential; ring
        _ = _ := by rw [integral_sub hstartInt hcrossInt, hcross, sub_zero]
    calc
      _ = |∫ ω, Cx ω - Cy ω ∂μ| := by rw [integral_sub hCx hCy]
      _ ≤ ∫ ω, |Cx ω - Cy ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, clock ω / 2 ∂μ :=
        integral_mono_ae (hCx.sub hCy).abs (hclockInt.div_const 2) hcost
      _ = (∫ ω, (step ω) ^ 2 ∂μ) / 2 := by rw [integral_div, hclock]
      _ ≤ potential δ / 2 := div_le_div_of_nonneg_right (hstep_bound.trans hstart_bound) (by norm_num)
