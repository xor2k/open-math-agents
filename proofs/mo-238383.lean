import OMAStatements.S_mo_238383
import Mathlib

open OMA.S_mo_238383

theorem OMA.solution : type_of% @OMA.S_mo_238383.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Minimal surface curvature identities
    intro k1 k2 hH
    have hk2 : k2 = -k1 := by linarith
    rw [hk2]
    exact ⟨by ring, by nlinarith [sq_nonneg k1], by ring, by nlinarith [sq_nonneg k1]⟩
  · -- (2) 1D Jacobi quadratic form integration by parts
    intro a b u K _ hua hub hd hcd hcu hcK
    have hprod : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => u s * deriv u s) ((deriv u t) ^ 2 + u t * deriv (deriv u) t) t :=
      fun t ht => by
        have h := (hd t ht).1.hasDerivAt.fun_mul (hd t ht).2.hasDerivAt
        have hv : deriv u t * deriv u t + u t * deriv (deriv u) t =
            (deriv u t) ^ 2 + u t * deriv (deriv u) t := by ring
        rwa [hv] at h
    have hftc : (∫ t in a..b, ((deriv u t) ^ 2 + u t * deriv (deriv u) t)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
        ((hcd.add hcu).intervalIntegrable (μ := MeasureTheory.volume)), hua, hub]; ring
    have h1 : (∫ t in a..b, u t * (-deriv (deriv u) t)) = ∫ t in a..b, (deriv u t) ^ 2 := by
      have hadd := intervalIntegral.integral_add (hcd.intervalIntegrable (μ := MeasureTheory.volume))
        (hcu.intervalIntegrable (μ := MeasureTheory.volume))
      rw [hftc] at hadd
      have hneg : (∫ t in a..b, u t * (-deriv (deriv u) t)) =
          -(∫ t in a..b, u t * deriv (deriv u) t) := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
      linarith
    have hsplit : (∫ t in a..b, u t * (-deriv (deriv u) t + 2 * K t * u t)) =
        (∫ t in a..b, u t * (-deriv (deriv u) t)) + ∫ t in a..b, 2 * K t * (u t) ^ 2 := by
      have hfn : (fun t => u t * (-deriv (deriv u) t + 2 * K t * u t)) =
          fun t => u t * (-deriv (deriv u) t) + 2 * K t * (u t) ^ 2 := funext fun t => by ring
      rw [hfn]
      have hc1 : ContinuousOn (fun t => u t * (-deriv (deriv u) t)) (Set.uIcc a b) := by
        exact (hcu.neg).congr fun t _ => by dsimp only [Pi.neg_apply]; ring
      exact intervalIntegral.integral_add hc1.intervalIntegrable hcK.intervalIntegrable
    rw [hsplit, h1, intervalIntegral.integral_add hcd.intervalIntegrable hcK.intervalIntegrable]
  · -- (3) Catenoid conformal curvature identities
    intro t
    have hch : 0 < Real.cosh t := Real.cosh_pos t
    have hsech : 0 < sech t := inv_pos.mpr hch
    refine ⟨by ring, by ring, neg_neg_of_pos (pow_pos hsech 4), by ring, ?_⟩
    unfold sech
    field_simp [hch.ne']
  · -- (4) Catenoid translation Jacobi zero mode u(t) = tanh t
    have hdtanh : ∀ t : ℝ, HasDerivAt Real.tanh ((sech t) ^ 2) t := fun t => by
      have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      have hfn : Real.tanh = fun s => Real.sinh s / Real.cosh s :=
        funext fun s => Real.tanh_eq_sinh_div_cosh s
      rw [hfn]
      have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hch
      have hv : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / (Real.cosh t) ^ 2 =
          (sech t) ^ 2 := by
        have hpyth := Real.cosh_sq_sub_sinh_sq t
        unfold sech; field_simp [hch]; nlinarith
      rwa [hv] at h
    have hd1 : deriv Real.tanh = fun t => (sech t) ^ 2 :=
      funext fun t => (hdtanh t).deriv
    have hd2 : ∀ t : ℝ, deriv (deriv Real.tanh) t = -2 * (sech t) ^ 2 * Real.tanh t := fun t => by
      rw [hd1]
      have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      have hinv : HasDerivAt sech (-(Real.sinh t) / (Real.cosh t) ^ 2) t := by
        unfold sech
        have h := (Real.hasDerivAt_cosh t).inv hch
        exact h
      have hsq := hinv.fun_pow 2
      have hv : (2 : ℕ) * (sech t) ^ (2 - 1) * (-(Real.sinh t) / (Real.cosh t) ^ 2) =
          -2 * (sech t) ^ 2 * Real.tanh t := by
        rw [Real.tanh_eq_sinh_div_cosh]; unfold sech; norm_num; field_simp [hch]
      exact (hv ▸ hsq).deriv
    have habs : ∀ t : ℝ, |Real.tanh t| < 1 := fun t => by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
        div_lt_one (Real.cosh_pos t)]
      have hpyth := Real.cosh_sq_sub_sinh_sq t
      have hsq : |Real.sinh t| ^ 2 < (Real.cosh t) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sinh t), Real.cosh_pos t]
    have htop : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
      have hfn : ∀ t : ℝ, Real.tanh t = (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := fun t => by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have he2 : Real.exp (-2 * t) = Real.exp (-t) / Real.exp t := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [he2]; field_simp [(Real.exp_pos t).ne']
      have hfn' : Real.tanh = fun t : ℝ => (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := funext hfn
      rw [hfn']
      have h0 : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
      simpa [Pi.div_def] using (h0.const_sub 1).div (h0.const_add 1) (by norm_num)
    have hbot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
      have hneg := htop.comp Filter.tendsto_neg_atBot_atTop
      have h := hneg.neg
      exact h.congr fun t => by simp [Real.tanh_neg]
    exact ⟨fun t => by rw [hd2 t]; ring, Real.tanh_zero, habs, htop, hbot⟩
