import OMAStatements.S_mo_161039

open MeasureTheory Set Metric
open scoped ENNReal
open OMA.S_mo_161039 (gaussianDensity)

/-- In polar coordinates, the distribution of the direction is the marginal over the radius. -/
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v _ h hh
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hd : Measurable (gaussianDensity μ v) := by
    unfold gaussianDensity
    fun_prop
  have hn : Measurable (fun x : E => h (‖x‖⁻¹ • x)) :=
    hh.comp (measurable_norm.inv.smul measurable_id)
  let f : E → ℝ≥0∞ := fun x => h (‖x‖⁻¹ • x) * gaussianDensity μ v x
  calc
    _ = ∫⁻ x, f x ∂volume := by
      rw [lintegral_withDensity_eq_lintegral_mul volume hd hn]
      exact lintegral_congr fun x => mul_comm _ _
    _ = _ := by
      let polarIntegrand : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
        fun p => h p.1.1 * gaussianDensity μ v (p.2.1 • p.1.1)
      have hmeas : Measurable polarIntegrand :=
        (hh.comp (measurable_subtype_coe.comp measurable_fst)).mul
          (hd.comp ((measurable_subtype_coe.comp measurable_snd).smul
            (measurable_subtype_coe.comp measurable_fst)))
      -- adapted from `integral_ball_eq_polar` in mo-452695.lean
      have hdim : Module.finrank ℝ E - 1 = d := by simp [E]
      have hpolar :
          (∫⁻ x, f x ∂volume) =
            ∫⁻ p, polarIntegrand p
              ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow d)) := by
        calc
          _ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.1 ∂((volume : Measure E).comap Subtype.val) := by
            rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,
              restrict_compl_singleton]
          _ = _ := by
            have hcomp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
              |>.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding polarIntegrand
            rw [hdim] at hcomp
            rw [← hcomp]
            refine lintegral_congr fun x => ?_
            have hx := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
            simp only [homeomorphUnitSphereProd_symm_apply_coe] at hx
            simp only [f, polarIntegrand]
            rw [hx, homeomorphUnitSphereProd_apply_fst_coe]
      rw [hpolar, lintegral_prod _ hmeas.aemeasurable]
      refine lintegral_congr fun u => ?_
      let g : ℝ → ℝ≥0∞ := fun r => gaussianDensity μ v (r • u.1)
      have hg : Measurable g := hd.comp (measurable_id.smul_const _)
      have hg' : Measurable (fun r : Ioi (0 : ℝ) => g r) := hg.comp measurable_subtype_coe
      have hw : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ d)) :=
        (measurable_subtype_coe.pow_const d).ennreal_ofReal
      change (∫⁻ r : Ioi (0 : ℝ), h u.1 * g r ∂Measure.volumeIoiPow d) = _
      rw [lintegral_const_mul _ hg']
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hw hg']
      exact (lintegral_congr fun r => mul_comm _ _).trans
        (lintegral_subtype_comap measurableSet_Ioi fun r => g r * ENNReal.ofReal (r ^ d))
