import OMAStatements.S_mo_244932
import Mathlib

open OMA.S_mo_244932

theorem OMA.solution : type_of% @OMA.S_mo_244932.main := by
  have hlog_neg : ∀ r : ℝ, 0 < r → r < 1 → Real.log r < 0 := fun r hr0 hr1 => Real.log_neg hr0 hr1
  have hlog_ne : ∀ r : ℝ, 0 < r → r < 1 → Real.log r ≠ 0 := fun r hr0 hr1 => (hlog_neg r hr0 hr1).ne
  have hpos_g : ∀ r : ℝ, 0 < r → r < 1 → 0 < cuspG r := fun r hr0 hr1 => by
    unfold cuspG; positivity [sq_pos_of_ne_zero (hlog_ne r hr0 hr1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Exact Kähler-Einstein equation Ric(g_E) = -g_E on (0, 1)
    intro r hr0 hr1
    refine ⟨hpos_g r hr0 hr1, ?_⟩
    have hd1_all : ∀ t : ℝ, 0 < t → t < 1 →
        t * deriv (fun u : ℝ => Real.log (cuspG u)) t = -2 - 2 / Real.log t := fun t ht0 ht1 => by
      have hln : Real.log t ≠ 0 := hlog_ne t ht0 ht1
      have hfn : (fun u : ℝ => Real.log (cuspG u)) =ᶠ[nhds t]
          fun u : ℝ => -Real.log 2 - 2 * Real.log u - 2 * Real.log (-Real.log u) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with u hu
        unfold cuspG
        have huln : 0 < -Real.log u := neg_pos.mpr (hlog_neg u hu.1 hu.2)
        rw [one_div, Real.log_inv, Real.log_mul (mul_ne_zero (by norm_num) (pow_pos hu.1 2).ne') (sq_pos_of_ne_zero (hlog_neg u hu.1 hu.2).ne).ne',
          Real.log_mul (by norm_num) (pow_pos hu.1 2).ne', Real.log_pow,
          show (Real.log u) ^ 2 = (-Real.log u) ^ 2 by ring, Real.log_pow]
        push_cast; ring
      rw [hfn.deriv_eq]
      have h1 : HasDerivAt (fun u : ℝ => -Real.log 2 - 2 * Real.log u) (-2 / t) t := by
        have h := ((Real.hasDerivAt_log ht0.ne').const_mul (2 : ℝ)).const_sub (-Real.log 2)
        have hv : -(2 * t⁻¹) = -2 / t := by ring
        rwa [hv] at h
      have h2 : HasDerivAt (fun u : ℝ => 2 * Real.log (-Real.log u)) (2 / (t * Real.log t)) t := by
        have hnl : HasDerivAt (fun u : ℝ => -Real.log u) (-t⁻¹) t :=
          (Real.hasDerivAt_log ht0.ne').fun_neg
        have hll := hnl.log (neg_pos.mpr (hlog_neg t ht0 ht1)).ne'
        have hm := hll.const_mul (2 : ℝ)
        have hv : 2 * (-t⁻¹ / -Real.log t) = 2 / (t * Real.log t) := by
          field_simp [ht0.ne', hln]
        rwa [hv] at hm
      rw [(h1.fun_sub h2).deriv]
      field_simp [ht0.ne', hln]
    have hfd1 : (fun s : ℝ => s * deriv (fun t : ℝ => Real.log (cuspG t)) s) =ᶠ[nhds r]
        fun s : ℝ => -2 - 2 / Real.log s := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩] with s hs
      exact hd1_all s hs.1 hs.2
    rw [hfd1.deriv_eq]
    have hlr : Real.log r ≠ 0 := hlog_ne r hr0 hr1
    have hd2 : HasDerivAt (fun s : ℝ => -2 - 2 / Real.log s) (2 / (r * (Real.log r) ^ 2)) r := by
      have hdiv := (hasDerivAt_const r (2 : ℝ)).fun_div (Real.hasDerivAt_log hr0.ne') hlr
      have h := hdiv.const_sub (-2 : ℝ)
      have hv : -((0 * Real.log r - 2 * r⁻¹) / (Real.log r) ^ 2) = 2 / (r * (Real.log r) ^ 2) := by
        field_simp [hr0.ne', hlr]; ring
      rwa [hv] at h
    rw [hd2.deriv]; unfold cuspG
    field_simp [hr0.ne', hlr]; ring
  · -- (2) Exact finite cusp area -> 1 / (2 log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∫ r in ε..(1 / 2 : ℝ), cuspG r * r) = 1 / (2 * Real.log 2) - 1 / (2 * (-Real.log ε)) :=
      fun ε hε0 hε1 => by
        let F : ℝ → ℝ := fun r => -1 / (2 * Real.log r)
        have hF : ∀ r ∈ Set.uIcc ε (1 / 2 : ℝ), HasDerivAt F (cuspG r * r) r := fun r hr => by
          rw [Set.uIcc_of_le hε1.le] at hr
          have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
          have hr1 : r < 1 := lt_of_le_of_lt hr.2 (by norm_num)
          have hlr : Real.log r ≠ 0 := hlog_ne r hr0 hr1
          have hd := (hasDerivAt_const r (-1 : ℝ)).fun_div
            ((Real.hasDerivAt_log hr0.ne').const_mul (2 : ℝ)) (mul_ne_zero (by norm_num) hlr)
          have hv : (0 * (2 * Real.log r) - (-1) * (2 * r⁻¹)) / (2 * Real.log r) ^ 2 = cuspG r * r := by
            unfold cuspG; field_simp [hr0.ne', hlr]; ring
          rwa [hv] at hd
        have hc : ContinuousOn (fun r => cuspG r * r) (Set.uIcc ε (1 / 2 : ℝ)) := by
          rw [Set.uIcc_of_le hε1.le]
          intro r hr
          have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
          have hr1 : r < 1 := lt_of_le_of_lt hr.2 (by norm_num)
          unfold cuspG
          have hd : ContinuousAt (fun s => 2 * s ^ 2 * (Real.log s) ^ 2) r :=
            ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
              ((Real.continuousAt_log hr0.ne').pow 2))
          have hd_ne : 2 * r ^ 2 * (Real.log r) ^ 2 ≠ 0 := by
            positivity [hr0, sq_pos_of_ne_zero (hlog_ne r hr0 hr1)]
          exact (((continuousAt_const.div hd hd_ne).mul continuousAt_id)).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
        dsimp only [F]
        have hln2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [hln2]
        field_simp [hlog2_pos.ne', hlog_ne ε hε0 (by linarith)]
    refine ⟨hint, ?_⟩
    have hlim_neg : Filter.Tendsto (fun ε : ℝ => -Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hinv0 : Filter.Tendsto (fun ε : ℝ => 1 / (2 * (-Real.log ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hm := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hlim_neg
      exact (tendsto_inv_atTop_zero.comp hm).congr fun ε => by simp [one_div]
    have htot := hinv0.const_sub (1 / (2 * Real.log 2))
    rw [sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ε hε
    exact (hint ε hε.1 hε.2).symm
  · -- (3) Exact infinite radial geodesic length -> +infty (completeness at D = {0})
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq_eq : ∀ r : ℝ, 0 < r → r < 1 →
        Real.sqrt (cuspG r) = 1 / (Real.sqrt 2 * r * (-Real.log r)) := fun r hr0 hr1 => by
      have hnl : 0 < -Real.log r := neg_pos.mpr (hlog_neg r hr0 hr1)
      have hrad : cuspG r = (1 / (Real.sqrt 2 * r * (-Real.log r))) ^ 2 := by
        unfold cuspG; rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∫ r in ε..(1 / 2 : ℝ), Real.sqrt (cuspG r)) =
          (Real.log (-Real.log ε) - Real.log (Real.log 2)) / Real.sqrt 2 := fun ε hε0 hε1 => by
      let F : ℝ → ℝ := fun r => -Real.log (-Real.log r) / Real.sqrt 2
      have hF : ∀ r ∈ Set.uIcc ε (1 / 2 : ℝ), HasDerivAt F (Real.sqrt (cuspG r)) r := fun r hr => by
        rw [Set.uIcc_of_le hε1.le] at hr
        have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
        have hr1 : r < 1 := lt_of_le_of_lt hr.2 (by norm_num)
        have hnl : 0 < -Real.log r := neg_pos.mpr (hlog_neg r hr0 hr1)
        have hd := ((Real.hasDerivAt_log hr0.ne').fun_neg.log hnl.ne').fun_neg.div_const (Real.sqrt 2)
        have hv : -(-r⁻¹ / -Real.log r) / Real.sqrt 2 = Real.sqrt (cuspG r) := by
          rw [hsq_eq r hr0 hr1]; field_simp [hr0.ne', hnl.ne', hsq2_pos.ne']
        rwa [hv] at hd
      have hc : ContinuousOn (fun r => Real.sqrt (cuspG r)) (Set.uIcc ε (1 / 2 : ℝ)) := by
        rw [Set.uIcc_of_le hε1.le]
        intro r hr
        have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
        have hr1 : r < 1 := lt_of_le_of_lt hr.2 (by norm_num)
        have hd : ContinuousAt (fun s => 2 * s ^ 2 * (Real.log s) ^ 2) r :=
          ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
            ((Real.continuousAt_log hr0.ne').pow 2))
        have hd_ne : 2 * r ^ 2 * (Real.log r) ^ 2 ≠ 0 := by
          positivity [hr0, sq_pos_of_ne_zero (hlog_ne r hr0 hr1)]
        exact (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div hd hd_ne)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
      dsimp only [F]
      have hln2 : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
      rw [hln2]; ring
    refine ⟨hint, ?_⟩
    have hlim_neg : Filter.Tendsto (fun ε : ℝ => -Real.log ε)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hll : Filter.Tendsto (fun ε : ℝ => Real.log (-Real.log ε))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Real.tendsto_log_atTop.comp hlim_neg
    have hsub := hll.atTop_add (tendsto_const_nhds (x := -Real.log (Real.log 2)))
    have hdiv := Filter.Tendsto.atTop_mul_const (inv_pos.mpr hsq2_pos) hsub
    have hdiv' : Filter.Tendsto
        (fun ε : ℝ => (Real.log (-Real.log ε) - Real.log (Real.log 2)) / Real.sqrt 2)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      hdiv.congr fun ε => by ring
    refine hdiv'.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ε hε
    exact (hint ε hε.1 hε.2).symm
  · -- (4) Induced singular Hermitian metric h = g_E⁻¹ -> 0 at D = {0}
    have hfn : (fun r : ℝ => (cuspG r)⁻¹) = fun r : ℝ => 2 * (r * Real.log r) ^ 2 := by
      funext r; unfold cuspG; rw [one_div, inv_inv]; ring
    rw [hfn]
    have h1 : Filter.Tendsto (fun r : ℝ => r * Real.log r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (h1.pow 2).const_mul (2 : ℝ)
