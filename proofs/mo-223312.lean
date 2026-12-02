import OMAStatements.S_mo_223312
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Filter
open scoped Topology

open OMA.S_mo_223312

private theorem detectionBound_limit (A : ℝ) :
    Tendsto (fun u : ℝ => detectionBound A u / u ^ 4) atTop (𝓝 1) := by
  have hsq : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hexp : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hscale : Tendsto (fun u : ℝ => 1 - u⁻¹ - A * (u⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (hinv.const_sub (1 : ℝ)).sub ((hinv.pow 2).const_mul A)
  have hlog : Tendsto (fun u : ℝ => Real.log 2 * (u⁻¹) ^ 4) atTop (𝓝 0) := by
    simpa using (hinv.pow 4).const_mul (Real.log 2)
  have h := ((hexp.const_sub (1 : ℝ)).mul (hscale.pow 2)).sub hlog
  simp only [sub_zero, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp [detectionBound]
  field_simp [hu.ne']

private theorem binaryMutualInformation_limit (p q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun η : ℝ => binaryMutualInformation p q η / η) (𝓝[>] 0)
      (𝓝 (binaryDivergence p q)) := by
  have ha : HasDerivAt (fun η : ℝ => q + η * (p - q)) (p - q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p - q)).const_add q
  have hb : HasDerivAt Real.binEntropy (Real.log (1 - q) - Real.log q)
      (q + (0 : ℝ) * (p - q)) := by
    simpa using Real.hasDerivAt_binEntropy hq₀.ne' hq₁.ne
  have h := ((hb.comp 0 ha).sub_const (Real.binEntropy q)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (Real.binEntropy q - Real.binEntropy p))
  have hv : (Real.log (1 - q) - Real.log q) * (p - q) +
        1 * (Real.binEntropy q - Real.binEntropy p) = binaryDivergence p q := by
    simp only [binaryDivergence, Real.binEntropy, Real.log_inv]
    ring
  rw [hv] at h
  simpa [Function.comp_def, binaryMutualInformation, div_eq_mul_inv, mul_comm] using
    h.tendsto_slope_zero_right

private theorem detector_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {noise phase reference : Ω → ℂ} {A : ℝ}
    (hnoise : Measurable noise) (hphase : ∀ w, ‖phase w‖ = 1)
    (href : ∀ w, ‖reference w‖ ≤ A) (hA : 0 ≤ A)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2)))
    (u : ℝ) (hu : 0 < u) (hthreshold : A < u ^ 2 - u) :
    let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
    let q := detector μ reference noise (u ^ 2 - u)
    1 - Real.exp (-(u ^ 2)) ≤ p ∧
      Real.exp (-((u ^ 2 - u + A) ^ 2)) ≤ q ∧
      q ≤ Real.exp (-((u ^ 2 - u - A) ^ 2)) ∧
      0 < q ∧ q < 1 ∧ detectionBound A u ≤ binaryDivergence p q := by
  dsimp only
  set t := u ^ 2 - u
  set p := detector μ (fun w => u ^ 2 • phase w) noise t
  set q := detector μ reference noise t
  have hp : 1 - Real.exp (-(u ^ 2)) ≤ p := by
    have hs : MeasurableSet {w | u ≤ ‖noise w‖} :=
      measurableSet_le measurable_const hnoise.norm
    rw [← htail u hu.le, ← probReal_compl_eq_one_sub hs]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    have hw' : ‖noise w‖ < u := lt_of_not_ge hw
    change t ≤ ‖u ^ 2 • phase w + noise w‖
    have h := norm_sub_le (u ^ 2 • phase w + noise w) (noise w)
    rw [add_sub_cancel_right, norm_smul, hphase, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] at h
    linarith [show t = u ^ 2 - u from rfl]
  have hqLower : Real.exp (-((t + A) ^ 2)) ≤ q := by
    rw [← htail (t + A) (by linarith)]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    change t + A ≤ ‖noise w‖ at hw
    change t ≤ ‖reference w + noise w‖
    have h := norm_sub_le (reference w + noise w) (reference w)
    rw [add_sub_cancel_left] at h
    linarith [href w]
  have hqUpper : q ≤ Real.exp (-((t - A) ^ 2)) := by
    rw [← htail (t - A) (sub_nonneg.mpr hthreshold.le)]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro w hw
    change t ≤ ‖reference w + noise w‖ at hw
    change t - A ≤ ‖noise w‖
    linarith [norm_add_le (reference w) (noise w), href w]
  have hq₀ : 0 < q := (Real.exp_pos _).trans_le hqLower
  have hq₁ : q < 1 :=
    hqUpper.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos (sub_pos.mpr hthreshold) 2)))
  have hp₁ : p ≤ 1 := measureReal_le_one
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hlog : Real.log q ≤ -((t - A) ^ 2) := by
    simpa only [Real.log_exp] using Real.log_le_log hq₀ hqUpper
  have hlog₁ : Real.log (1 - q) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith)
  refine ⟨hp, hqLower, hqUpper, hq₀, hq₁, ?_⟩
  change (1 - Real.exp (-(u ^ 2))) * (t - A) ^ 2 - Real.log 2 ≤ binaryDivergence p q
  unfold binaryDivergence
  linarith [Real.binEntropy_le_log_two (p := p),
    mul_le_mul_of_nonneg_right hp (sq_nonneg (t - A)),
    mul_le_mul_of_nonneg_left hlog hp₀,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp₁) hlog₁]

theorem OMA.solution : type_of% @OMA.S_mo_223312.main := by
  refine ⟨detectionBound_limit, binaryMutualInformation_limit, ?_⟩
  intro Ω _ μ _ noise phase reference A hnoise hphase href hA htail
  have hbounds := detector_bounds μ hnoise hphase href hA htail
  refine ⟨hbounds, ?_⟩
  let p (u : ℝ) := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
  let q (u : ℝ) := detector μ reference noise (u ^ 2 - u)
  have hlarge : ∀ᶠ u : ℝ in atTop, 0 < u ∧ A < u ^ 2 - u := by
    filter_upwards [eventually_gt_atTop (A + 2)] with u hu
    have hpos : 0 < u := by linarith
    have h₂ : 0 ≤ u - 2 := by linarith
    exact ⟨hpos, by nlinarith [mul_nonneg hpos.le h₂]⟩
  have hdivergence (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ u : ℝ in atTop, 1 - ε < binaryDivergence (p u) (q u) / u ^ 4 := by
    have hnear := (detectionBound_limit A).eventually_const_lt (show 1 - ε < 1 by linarith)
    filter_upwards [hlarge, hnear] with u hu huNear
    obtain ⟨_, _, _, _, _, hbound⟩ := hbounds u hu.1 hu.2
    exact huNear.trans_le (div_le_div_of_nonneg_right hbound (by positivity))
  refine ⟨hdivergence, ?_⟩
  intro ε hε
  obtain ⟨u, ⟨hu, hthreshold⟩, hstrict⟩ := (hlarge.and (hdivergence ε hε)).exists
  obtain ⟨_, _, _, hq₀, hq₁, _⟩ := hbounds u hu hthreshold
  refine ⟨u, hu, ?_⟩
  have h := (binaryMutualInformation_limit (p u) (q u) hq₀ hq₁).div_const (u ^ 4)
  simpa only [div_div] using h.eventually_const_lt hstrict
