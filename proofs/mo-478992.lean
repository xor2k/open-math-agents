import OMAStatements.S_mo_478992

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.Mo478992

open OMA.S_mo_478992

private noncomputable def sigma (t : ℝ) (x : State 1) : Diffusion 1 :=
  fun _ _ => x 0 / Real.sqrt t

private lemma continuous_coord : Continuous (fun x : State 1 => x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

private lemma integrable_inv_sqrt : IntegrableInTime (fun t => (Real.sqrt t)⁻¹) := by
  intro T hT
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2 : ℝ)) hT).2 (by norm_num)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  change t ^ (-(1 / 2 : ℝ)) = _
  rw [Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]

private lemma sigma_norm_le (t : ℝ) (x : State 1) :
    diffusionNorm (sigma t x) ≤ (Real.sqrt t)⁻¹ * ‖x‖ := by
  have hnonneg : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg t)
  simp only [diffusionNorm, diffusionSq, Fin.sum_univ_one, sigma, Real.sqrt_sq_eq_abs,
    div_eq_mul_inv, abs_mul, abs_of_nonneg hnonneg]
  rw [mul_comm |x 0|]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) hnonneg

private lemma no_solution :
    ¬ HasWeakLocalSolution (fun _ _ => 0) sigma (WithLp.toLp 2 (fun _ => 1)) := by
  intro h
  obtain ⟨Ω, mΩ, P, hP, _, X, τ, _, _, hpaths, hint, _, _⟩ := h
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  have hint_one := ae_all_iff.mpr (fun n => (hint n 1).mono (fun _ hω => hω.2))
  obtain ⟨ω, ⟨hstart, _, ⟨n, hn⟩, hcont⟩, hω⟩ := (hpaths.and hint_one).exists
  let Y (s : ℝ) : ℝ := X (min s.toNNReal (τ n ω)) ω 0
  have hY : Continuous Y :=
    continuous_coord.comp ((hcont n).comp continuous_real_toNNReal)
  have hY0 : Y 0 = 1 := by
    simp [Y, hstart]
  obtain ⟨ε, hε, hclose⟩ :=
    Metric.continuousAt_iff.mp (hY.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let T : ℝ := min ε (↑(min (1 : ℝ≥0) (τ n ω)) : ℝ)
  have hT : 0 < T := lt_min hε (by exact_mod_cast lt_min zero_lt_one hn)
  have hint_T := (hω n).mono_set (Ioo_subset_Ioo le_rfl (min_le_right _ _) :
    Ioo 0 T ⊆ Ioo 0 (↑(min (1 : ℝ≥0) (τ n ω)) : ℝ))
  have hinv : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo 0 T) := by
    refine (hint_T.const_mul 4).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsε : s < ε := hs.2.trans_le (min_le_left _ _)
    have hdist : dist s 0 < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hs.1.le] using hsε
    have hnear := hclose hdist
    rw [hY0, Real.dist_eq, abs_lt] at hnear
    have hhalf : 1 / 2 < Y s := by linarith [hnear.1]
    have hstop : s.toNNReal ≤ τ n ω := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]
      exact (hs.2.le.trans (min_le_right _ _)).trans (by exact_mod_cast min_le_right 1 (τ n ω))
    have hcoord : 1 / 2 < X s.toNNReal ω 0 := by
      simpa [Y, min_eq_left hstop] using hhalf
    have hsq : 1 ≤ 4 * (X s.toNNReal ω 0) ^ 2 := by
      nlinarith [sq_nonneg (X s.toNNReal ω 0 - 1 / 2)]
    simp only [Real.norm_eq_abs, ← one_div s, abs_of_nonneg (one_div_nonneg.mpr hs.1.le),
      diffusionSq, Fin.sum_univ_one, sigma, div_pow, Real.sq_sqrt hs.1.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsq hs.1.le
  exact (lt_irrefl (-1 : ℝ)) <|
    (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hT).1
      (by simpa only [Real.rpow_neg_one] using hinv)

end OMA.Mo478992

open OMA.Mo478992 OMA.S_mo_478992 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478992.main) := by
  intro h
  apply no_solution
  apply h 1 (by decide) (fun _ _ => 0) sigma
  · exact measurable_const
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact (continuous_coord.measurable.comp measurable_snd).div
      (Real.continuous_sqrt.measurable.comp measurable_fst)
  · intro t
    exact continuous_const
  · intro t
    exact continuous_pi fun _ => continuous_pi fun _ => continuous_coord.div_const _
  · intro T hT
    simp [sigma, diffusionSq, IntegrableOn]
  · intro R hR
    refine ⟨fun t => (Real.sqrt t)⁻¹ * R, fun T hT => (integrable_inv_sqrt T hT).mul_const R, ?_⟩
    intro t ht x hx
    simp only [norm_zero, zero_add]
    exact (sigma_norm_le t x).trans
      (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (Real.sqrt_nonneg t)))
  · refine ⟨fun t => (Real.sqrt t)⁻¹, integrable_inv_sqrt, ?_⟩
    intro t ht x y
    have hsub : sigma t x - sigma t y = sigma t (x - y) := by
      funext i j
      simp only [Pi.sub_apply, sigma, PiLp.sub_apply, sub_div]
    simpa only [sub_self, norm_zero, zero_add, hsub] using sigma_norm_le t (x - y)
