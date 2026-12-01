import OMAStatements.S_mo_271268

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_271268.main := by
  intro integrable_ratio
  let g (x : ℝ) : ℝ := if x = 0 then 1 else |x|
  have hg_pos (x : ℝ) : 0 < g x := by
    by_cases hx : x = 0
    · simp [g, hx, zero_lt_one]
    · simp [g, hx, abs_pos.mpr hx]
  have hg_ae : g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] (fun x => |x|) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx
    simp [g, hx]
  have abs_cont : Continuous (fun x : ℝ => |x|) := continuous_id.abs
  have hg_int : (∫ x in Icc (-1 : ℝ) 1, g x) = 1 := by
    have right : (∫ x in (0 : ℝ)..1, |x|) = 1 / 2 := by
      calc
        (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (0 : ℝ)..1, x := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le zero_le_one] at hx
          exact abs_of_nonneg hx.1
        _ = 1 / 2 := by rw [integral_id]; norm_num
    have left : (∫ x in (-1 : ℝ)..0, |x|) = ∫ x in (0 : ℝ)..1, |x| := by
      simpa only [abs_neg, neg_zero] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x => |x|)).symm
    rw [integral_congr_ae hg_ae, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (abs_cont.intervalIntegrable (-1) 0) (abs_cont.intervalIntegrable 0 1),
      left, right]
    norm_num
  have h := integrable_ratio (fun _ => 1 / 2) g
    (by intro x hx; norm_num) (fun x _ => hg_pos x)
    continuous_const.integrableOn_Icc (abs_cont.integrableOn_Icc.congr hg_ae.symm)
    (by rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]; norm_num)
    hg_int
  have hsmall : IntegrableOn (fun x => (1 / 2 : ℝ) / g x) (Ioc (0 : ℝ) 1) :=
    h.mono_set (fun _ hx => ⟨by linarith [hx.1], hx.2⟩)
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (0 : ℝ) 1) := by
    have hscaled : IntegrableOn (fun x => 2 * ((1 / 2 : ℝ) / g x)) (Ioc (0 : ℝ) 1) :=
      Integrable.const_mul hsmall 2
    refine hscaled.congr_fun (fun x hx => ?_) measurableSet_Ioc
    have hx_pos : 0 < x := hx.1
    simp [g, hx_pos.ne', abs_of_pos hx_pos, div_eq_mul_inv]
  have hInterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hinv
  have hzero := intervalIntegrable_inv_iff.mp hInterval
  rw [uIcc_of_le zero_le_one] at hzero
  exact hzero.elim zero_ne_one (fun hn => hn ⟨le_rfl, zero_le_one⟩)
