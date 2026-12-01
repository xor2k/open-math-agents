import OMAStatements.S_mo_375632

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace OMA.Mo375632

open OMA.S_mo_375632

private theorem imbalance_eq (n : ℕ) : imbalance n = -4 := by
  simp only [imbalance, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

private theorem continuedEta_series (s : ℂ) (hs : 2 < s.re) :
    continuedEta s = ∑' n : ℕ, (imbalance n : ℂ) / (n + 1 : ℂ)^s := by
  simp only [continuedEta, imbalance_eq, Int.cast_neg, Int.cast_ofNat]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < s.re), ← tsum_mul_left]
  simp only [← mul_div_assoc, mul_one]

private theorem continuedEta_analytic : AnalyticAt ℂ continuedEta 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hn : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 1 :=
    isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)
  filter_upwards [hn] with z hz
  exact (differentiableAt_riemannZeta hz).const_mul (-4)

private theorem gaussian_integrable : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
  simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one

private theorem erfc_zero : erfc 0 = 1 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  rw [erfc, h]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

private theorem erfc_eq_interval (x : ℝ) :
    erfc x = 1 - (2 / Real.sqrt Real.pi) * ∫ t : ℝ in 0..x, Real.exp (-(t ^ 2)) := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := x)
    gaussian_integrable.integrableOn
    gaussian_integrable.integrableOn
  rw [← h, mul_sub]
  rw [← erfc, erfc_zero, erfc]
  ring

private theorem erfc_deriv_zero :
    HasDerivAt erfc (-(2 / Real.sqrt Real.pi)) 0 := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0 : ℝ) 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt
  have hd := (h.const_mul (2 / Real.sqrt Real.pi)).const_sub 1
  simpa [← erfc_eq_interval] using hd

private theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.exp_nonneg _)

private theorem erfc_le_exp (x : ℝ) :
    erfc x ≤ (2 / Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-x)) := by
  unfold erfc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_exp_neg_Ioi x, ← integral_const_mul]
  refine setIntegral_mono gaussian_integrable.integrableOn
    ((integrableOn_exp_neg_Ioi x).const_mul _) ?_
  intro t
  change Real.exp (-(t ^ 2)) ≤ Real.exp 1 * Real.exp (-t)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 1)])

private theorem summable_erfc {β : ℝ} (hβ : 0 < β) :
    Summable fun n : ℕ => erfc ((n + 1 : ℝ) * Real.sqrt β) := by
  let r := Real.exp (-Real.sqrt β)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.sqrt_pos.2 hβ))
  have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-Real.sqrt β)) hr
  refine Summable.of_nonneg_of_le (fun _ => erfc_nonneg _)
    (fun n => (erfc_le_exp _).trans_eq ?_)
    (hg.mul_left ((2 / Real.sqrt Real.pi) * (Real.exp 1 * r)))
  rw [add_mul, one_mul, neg_add, Real.exp_add, ← mul_neg, Real.exp_nat_mul]
  dsimp [r]
  ring

private theorem cutoff_eq (β : ℝ) :
    cutoff β = -4 * ∑' n : ℕ, erfc ((n + 1 : ℝ) * Real.sqrt β) := by
  simp only [cutoff, imbalance_eq, Int.cast_neg, Int.cast_ofNat, tsum_mul_left]

private theorem cutoff_tendsto : Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-b / 4)
  have hb : (-4 : ℝ) * N < b := by linarith
  have hc : ContinuousAt (fun β : ℝ => Real.sqrt β) 0 :=
    Real.continuous_sqrt.continuousAt
  have ht (n : ℕ) :
      Tendsto (fun β : ℝ => (-4 : ℝ) * erfc ((n + 1 : ℝ) * Real.sqrt β))
        (𝓝[>] 0) (𝓝 (-4)) := by
    have harg := hc.const_mul ((n : ℝ) + 1)
    have h := (erfc_deriv_zero.continuousAt.comp_of_eq harg (by simp)).const_mul (-4)
    simpa [Function.comp_def, erfc_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := tendsto_finsetSum (Finset.range N) fun n _ => ht n
  have hlim : (∑ _n ∈ Finset.range N, (-4 : ℝ)) < b := by
    simpa [mul_comm] using hb
  filter_upwards [hsum.eventually (gt_mem_nhds hlim),
    eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with β hβsum hβ
  have hle := (summable_erfc hβ).sum_le_tsum (Finset.range N) (fun n _ => erfc_nonneg _)
  rw [cutoff_eq]
  exact ((mul_le_mul_of_nonpos_left hle (by norm_num : (-4 : ℝ) ≤ 0)).trans
    (by simpa only [Finset.mul_sum] using hβsum.le))

private theorem erfc_sqrt_tendsto :
    Tendsto (fun β : ℝ => erfc (Real.sqrt β)) (𝓝[>] 0) (𝓝 1) := by
  have h := erfc_deriv_zero.continuousAt.comp_of_eq
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))) Real.sqrt_zero
  simpa [Function.comp_def, erfc_zero] using h.tendsto.mono_left nhdsWithin_le_nhds

/-- Squaring the variable forces a zero right derivative for any differentiable extension. -/
private theorem erfc_sqrt_no_extension :
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧
      f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β) := by
  rintro ⟨f, hf, heq⟩
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hs' : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact pow_pos (show 0 < x from hx) 2
  have he : (fun x : ℝ => f (x ^ 2)) =ᶠ[𝓝[>] 0] erfc := by
    filter_upwards [heq.comp_tendsto hs',
      eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx hpos
    simpa [Function.comp_def, Real.sqrt_sq hpos.le] using hx
  have hd : HasDerivAt (fun x : ℝ => f (x ^ 2)) 0 0 := by
    simpa [Function.comp_def] using
      hf.differentiableAt.hasDerivAt.comp_of_eq 0 hs (by simp)
  have hval : f ((0 : ℝ) ^ 2) = erfc 0 := tendsto_nhds_unique
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_congr' he).2 (erfc_deriv_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hz := (hd.hasDerivWithinAt.congr_of_eventuallyEq he.symm hval.symm).derivWithin
    (uniqueDiffWithinAt_Ioi 0)
  rw [erfc_deriv_zero.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)] at hz
  exact (ne_of_lt (neg_neg_of_pos (by positivity : 0 < 2 / Real.sqrt Real.pi))) hz

end OMA.Mo375632

open OMA.S_mo_375632 OMA.Mo375632 in
theorem OMA.solution : type_of% @OMA.S_mo_375632.main := by
  refine ⟨⟨continuedEta_series, continuedEta_analytic, ?_, ?_, cutoff_tendsto, ?_⟩,
    erfc_sqrt_tendsto, erfc_sqrt_no_extension⟩
  · norm_num [continuedEta, riemannZeta_zero]
  · intro β hβ
    simpa only [imbalance_eq, Int.cast_neg, Int.cast_ofNat] using
      (summable_erfc hβ).mul_left (-4)
  · rintro ⟨f, hf, heq⟩
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact not_tendsto_atBot_of_tendsto_nhds ((tendsto_congr' heq).1 ht) cutoff_tendsto
