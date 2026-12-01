import OMAStatements.S_arxiv_2106_08084

open OMA.S_arxiv_2106_08084 Filter MeasureTheory Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hcube : MeasurableSet (cube d) := by
    have hclosed : IsClosed (⋂ i : Fin (d + 1), (fun x : Space d => x i) ⁻¹' Icc (0 : ℝ) 1) :=
      isClosed_iInter fun i => isClosed_Icc.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i)
    simpa only [cube, Set.ofPred_forall, preimage] using hclosed.measurableSet
  let g := (cube d).indicator f
  have hg : Integrable g volume := hf.integrable_indicator hcube
  have hdiff := VitaliFamily.ae_tendsto_average_norm_sub
    (Besicovitch.vitaliFamily (volume : Measure (Space d))) hg.locallyIntegrable
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem hcube] with x hx hxCube
  have hpoint : LebesguePointOnCube f x := hx.comp (Besicovitch.tendsto_filterAt volume x)
  refine ⟨hpoint, ?_⟩
  rintro E hE ⟨a, r, ha, hr, hshape⟩
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n => (hshape n).1⟩
  change Tendsto (fun s : ℝ => ⨍ y in closedBall x s, ‖g y - g x‖ ∂volume)
    (𝓝[>] 0) (𝓝 0) at hpoint
  have hlim : Tendsto (fun n => (⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume) / a)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using (hpoint.comp hr').div_const a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  obtain ⟨hrPos, hsub, hsize⟩ := hshape n
  have hsubClosed : E n ⊆ closedBall x (r n) := hsub.trans ball_subset_closedBall
  have hballFinite : volume (closedBall x (r n)) < ⊤ := measure_closedBall_lt_top
  have hEFinite : volume (E n) ≠ ⊤ := ((measure_mono hsubClosed).trans_lt hballFinite).ne
  have hballPos : 0 < volume.real (closedBall x (r n)) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hrPos).ne' hballFinite.ne
  have hsizeClosed : a * volume.real (closedBall x (r n)) ≤ volume.real (E n) := by
    rwa [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  have hEPos : 0 < volume.real (E n) := (mul_pos ha hballPos).trans_le hsizeClosed
  have hENe : volume (E n) ≠ 0 := by
    intro hzero
    simp [measureReal_def, hzero] at hEPos
  have hfg : (⨍ y in E n, f y ∂volume) = ⨍ y in E n, g y ∂volume :=
    setAverage_congr_fun (hE n).1 <| Eventually.of_forall fun y hy =>
      (indicator_of_mem ((hE n).2 hy) f).symm
  have herror : ‖(⨍ y in E n, f y ∂volume) - f x‖ ≤
      ⨍ y in E n, ‖g y - g x‖ ∂volume := by
    have hcenter : f x = g x := (indicator_of_mem hxCube f).symm
    calc
      ‖(⨍ y in E n, f y ∂volume) - f x‖ =
          ‖(⨍ y in E n, g y ∂volume) - (⨍ _ in E n, g x ∂volume)‖ := by
        rw [hfg, setAverage_const hENe hEFinite, hcenter]
      _ ≤ _ := by
        simp_rw [setAverage_eq']
        rw [← integral_sub]
        · exact norm_integral_le_integral_norm _
        · exact (integrable_inv_smul_measure hENe hEFinite).2 hg.integrableOn
        · exact (integrable_inv_smul_measure hENe hEFinite).2 (integrableOn_const hEFinite)
  refine herror.trans ?_
  have hnorm : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x (r n)) volume :=
    (hg.integrableOn.sub (integrableOn_const hballFinite.ne)).norm
  have hmono := setIntegral_mono_set hnorm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hsubClosed)
  simp only [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_div, mul_comm _ a]
  exact div_le_div₀ (integral_nonneg fun _ => norm_nonneg _) hmono
    (mul_pos ha hballPos) hsizeClosed
