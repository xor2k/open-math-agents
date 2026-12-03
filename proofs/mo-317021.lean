import OMAStatements.S_mo_317021
import Mathlib

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hf hi h
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (b * s) with hA
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(b * s)) * f s with hG
  have hAc : Continuous (fun s : ℝ => Real.exp (b * s)) := by fun_prop
  have hAd : ∀ t, HasDerivAt A (Real.exp (b * t)) t := fun t =>
    (hAc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hApos : ∀ t, 0 < t → 0 < A t := by
    intro t ht
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hAc.intervalIntegrable _ _)
      (fun s _ => Real.exp_pos _) ht
  have hphi : ∀ t, Real.exp (b * t) - b * A t = 1 := by
    have hd : ∀ t, HasDerivAt (fun t => Real.exp (b * t) - b * A t) 0 t := by
      intro t
      have h1 : HasDerivAt (fun t => Real.exp (b * t)) (Real.exp (b * t) * b) t := by
        simpa using ((hasDerivAt_id t).const_mul b).exp
      exact (h1.sub ((hAd t).const_mul b)).congr_deriv (by ring)
    intro t
    have := is_const_of_deriv_eq_zero (f := fun t => Real.exp (b * t) - b * A t)
      (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
    simpa [hA] using this
  have hgi : IntervalIntegrable (fun s => Real.exp (-(b * s)) * f s) volume 0 1 :=
    hi.continuousOn_mul (by fun_prop)
  have hGc : ContinuousOn G (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hgi)
    simpa [uIcc_of_le zero_le_one] using this
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, f t * A t + Real.exp (b * t) * G t = 0 := by
    intro t ht
    have e := h t ht
    rw [intervalIntegral.integral_const_mul] at e
    have e2 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s)
        = (c * Real.exp (b * t)) * G t := by
      rw [hG, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      simp only
      rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]; ring
    rw [e2] at e
    have : c * (f t * A t + Real.exp (b * t) * G t) = 0 := by rw [← e]; ring
    simpa [hc] using this
  have hfeq : ∀ t ∈ Ioc (0 : ℝ) 1, f t = -(Real.exp (b * t) * G t) / A t := by
    intro t ht
    have := key t ht
    have hp := hApos t ht.1
    field_simp
    linarith
  have hfc : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t := by
    intro t ht
    have hev : (fun t => -(Real.exp (b * t) * G t) / A t) =ᶠ[𝓝 t] f := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hfeq s ⟨hs.1, hs.2.le⟩).symm
    refine ContinuousAt.congr ?_ hev
    have hGt : ContinuousAt G t := hGc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact ((by fun_prop : Continuous fun t => Real.exp (b*t)).continuousAt.mul hGt).neg.div
      (hAd t).continuousAt (hApos t ht.1).ne'
  have hGd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (Real.exp (-(b * t)) * f t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hgi.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2.le)
    · exact (by fun_prop : Measurable fun s => Real.exp (-(b * s)) * f s).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(b * s))).continuousAt).mul (hfc t ht)
  set P : ℝ → ℝ := fun t => G t * (A t * Real.exp (-(b * t))) with hP
  have hPd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (-(b * t))) (Real.exp (-(b * t)) * (-b)) t := by
      simpa using ((hasDerivAt_id t).const_mul b).neg.exp
    have := (hGd t ht).mul ((hAd t).mul h1)
    simp only [Pi.mul_apply] at this
    have k := key t ⟨ht.1, ht.2.le⟩
    have p := hphi t
    have e1 : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by rw [← Real.exp_add]; simp
    exact this.congr_deriv (by linear_combination (Real.exp (-(b * t)) * Real.exp (-(b * t))) * k + G t * Real.exp (-(b*t)) * p - G t * Real.exp (-(b*t)) * e1)
  intro t ht
  have hPc : ContinuousOn P (Icc 0 t) := by
    apply ContinuousOn.mul (hGc.mono (Icc_subset_Icc le_rfl ht.2))
    exact ((fun x => (hAd x).continuousAt) |> continuous_iff_continuousAt.mpr |>.mul (by fun_prop)).continuousOn
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) ht.1 hPc
    (fun x hx => hPd x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
  have hP0 : P 0 = 0 := by simp [hP, hG]
  have hPt : P t = 0 := by
    rw [hP0] at hx'
    have := ht.1.ne'
    field_simp at hx'
    linarith
  have hGt : G t = 0 := by
    have := mul_eq_zero.mp hPt
    rcases this with h | h
    · exact h
    · exfalso; exact (mul_pos (hApos t ht.1) (Real.exp_pos _)).ne' h
  rw [hfeq t ht, hGt]; simp
