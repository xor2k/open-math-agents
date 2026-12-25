import OMAStatements.S_mo_259112
import Mathlib

open OMA.S_mo_259112

theorem OMA.solution : type_of% @OMA.S_mo_259112.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) (kappa o exp)''(t) = exp(t) * (r * kappa'(r))'|_{r = exp t} >= 0
    intro κ t hκ hd2 hlap
    have hd1 : deriv (fun u : ℝ => κ (Real.exp u)) =ᶠ[nhds t]
        fun u : ℝ => Real.exp u * deriv κ (Real.exp u) := by
      have hev : ∀ᶠ u in nhds t, DifferentiableAt ℝ κ (Real.exp u) :=
        Real.continuous_exp.continuousAt.eventually hκ
      filter_upwards [hev] with u hu
      have h := hu.hasDerivAt.comp u (Real.hasDerivAt_exp u)
      have hv : deriv κ (Real.exp u) * Real.exp u = Real.exp u * deriv κ (Real.exp u) := mul_comm _ _
      exact (hv ▸ h).deriv
    rw [hd1.deriv_eq]
    have hprod : DifferentiableAt ℝ (fun s : ℝ => s * deriv κ s) (Real.exp t) :=
      differentiableAt_id.mul hd2
    have hcomp : HasDerivAt (fun u : ℝ => Real.exp u * deriv κ (Real.exp u))
        (deriv (fun s : ℝ => s * deriv κ s) (Real.exp t) * Real.exp t) t :=
      hprod.hasDerivAt.comp t (Real.hasDerivAt_exp t)
    rw [hcomp.deriv]
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have hsq_pos : 0 < Real.exp t ^ 2 := pow_pos he_pos 2
    have hmul : 0 ≤ Real.exp t ^ 2 * ((Real.exp t)⁻¹ * deriv (fun s : ℝ => s * deriv κ s) (Real.exp t)) :=
      mul_nonneg hsq_pos.le hlap
    have hsimp : Real.exp t ^ 2 * ((Real.exp t)⁻¹ * deriv (fun s : ℝ => s * deriv κ s) (Real.exp t)) =
        deriv (fun s : ℝ => s * deriv κ s) (Real.exp t) * Real.exp t := by
      field_simp [he_pos.ne']
    linarith
  · -- (2) Exact unit-disk Bergman norm of z^k: int_0^1 2 r^(2k+1) dr = 1 / (k + 1)
    intro k
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
        HasDerivAt (fun s : ℝ => s ^ (2 * k + 2) / ((k : ℝ) + 1)) (2 * r ^ (2 * k + 1)) r :=
      fun r _ => by
        have h := (hasDerivAt_pow (2 * k + 2) r).div_const ((k : ℝ) + 1)
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hv : ((2 * k + 2 : ℕ) : ℝ) * r ^ (2 * k + 2 - 1) / ((k : ℝ) + 1) =
            2 * r ^ (2 * k + 1) := by
          push_cast; field_simp [hne]
        rwa [hv] at h
    have hc : Continuous (fun r : ℝ => 2 * r ^ (2 * k + 1)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.continuousOn.intervalIntegrable (μ := MeasureTheory.volume))]
    simp [zero_pow (by omega : 2 * k + 2 ≠ 0)]
  · -- (3) Singular weight klt integrability: int_eps^1 2 r^(2(k-alpha)+1) -> 1/(k+1-alpha)
    intro k α hα
    set β : ℝ := 2 * ((k : ℝ) + 1 - α)
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ r in ε..(1 : ℝ), 2 * r ^ (2 * ((k : ℝ) - α) + 1)) =
          (1 - ε ^ β) / ((k : ℝ) + 1 - α) := fun ε hε0 hε1 => by
      have hF : ∀ r ∈ Set.uIcc ε (1 : ℝ),
          HasDerivAt (fun s : ℝ => s ^ β / ((k : ℝ) + 1 - α))
            (2 * r ^ (2 * ((k : ℝ) - α) + 1)) r := fun r hr => by
        rw [Set.uIcc_of_le hε1.le] at hr
        have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
        have h := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hr0.ne')).div_const ((k : ℝ) + 1 - α)
        have hsub : β - 1 = 2 * ((k : ℝ) - α) + 1 := by dsimp only [β]; ring
        have hne : (k : ℝ) + 1 - α ≠ 0 := by linarith
        have hv : β * r ^ (β - 1) / ((k : ℝ) + 1 - α) = 2 * r ^ (2 * ((k : ℝ) - α) + 1) := by
          rw [hsub]; dsimp only [β]; field_simp [hne]
        rwa [hv] at h
      have hc : ContinuousOn (fun r : ℝ => 2 * r ^ (2 * ((k : ℝ) - α) + 1)) (Set.uIcc ε (1 : ℝ)) := by
        rw [Set.uIcc_of_le hε1.le]
        intro r hr
        have hr0 : 0 < r := lt_of_lt_of_le hε0 hr.1
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const r _ (Or.inl hr0.ne'))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
      rw [Real.one_rpow]; ring
    have hp : Filter.Tendsto (fun ε : ℝ => ε ^ β) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)
      simpa [Real.zero_rpow hβ_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun ε : ℝ => (1 - ε ^ β) / ((k : ℝ) + 1 - α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / ((k : ℝ) + 1 - α))) := by
      simpa using (hp.const_sub 1).div_const ((k : ℝ) + 1 - α)
    refine hlim.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds one_pos)] with ε hε
    exact (hint ε hε.1 hε.2).symm
  · -- (4) Log-canonical threshold divergence at alpha = k + 1
    have hint : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ r in ε..(1 : ℝ), 2 * r⁻¹) = -2 * Real.log ε := fun ε hε0 hε1 => by
      have hF : ∀ r ∈ Set.uIcc ε (1 : ℝ),
          HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * r⁻¹) r := fun r hr => by
        rw [Set.uIcc_of_le hε1.le] at hr
        exact (Real.hasDerivAt_log (lt_of_lt_of_le hε0 hr.1).ne').const_mul 2
      have hc : ContinuousOn (fun r : ℝ => 2 * r⁻¹) (Set.uIcc ε (1 : ℝ)) := by
        rw [Set.uIcc_of_le hε1.le]
        intro r hr
        exact (continuousAt_const.mul (continuousAt_id.inv₀ (lt_of_lt_of_le hε0 hr.1).ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume))]
      rw [Real.log_one]; ring
    have hneg : Filter.Tendsto (fun ε : ℝ => -Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hneg
    have hlim : Filter.Tendsto (fun ε : ℝ => -2 * Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      hmul.congr fun ε => by ring
    refine hlim.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds one_pos)] with ε hε
    exact (hint ε hε.1 hε.2).symm
  · -- (5) Circle Cauchy-Schwarz / mean-value inequality via variance >= 0
    intro f hf
    set c : ℝ := (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)
    have hpi : 0 < 2 * Real.pi := by positivity
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hpi.le fun θ _ => sq_nonneg _
    have hexp : (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - c) ^ 2) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2) -
          2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) + 2 * Real.pi * c ^ 2 := by
      have hfn : (fun θ : ℝ => (f θ - c) ^ 2) = fun θ : ℝ => (f θ ^ 2 - 2 * c * f θ) + c ^ 2 :=
        funext fun θ => by ring
      rw [hfn,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun θ => f θ ^ 2 - 2 * c * f θ).continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
          (continuous_const.continuousOn.intervalIntegrable (μ := MeasureTheory.volume)),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun θ => f θ ^ 2).continuousOn.intervalIntegrable (μ := MeasureTheory.volume))
          ((by fun_prop : Continuous fun θ => 2 * c * f θ).continuousOn.intervalIntegrable (μ := MeasureTheory.volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hexp] at hnn
    have hmul : 0 ≤ (2 * Real.pi) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2) -
          2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) + 2 * Real.pi * c ^ 2) :=
      mul_nonneg hpi.le hnn
    have hcancel : 2 * Real.pi * c = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      dsimp only [c]; field_simp [hpi.ne']
    nlinarith
