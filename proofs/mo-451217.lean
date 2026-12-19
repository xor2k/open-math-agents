import OMAStatements.S_mo_451217
open MeasureTheory ProbabilityTheory OMA.S_mo_451217

theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hγ X hX hind hlaw a
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hnn : ∀ x : ℝ, 0 ≤ cauchyPDFReal 0 γ x := fun x => (cauchyPDF_pos 0 hγ0 x).le
  have : IsProbabilityMeasure μ := by
    have h := hlaw 0
    constructor
    have : (μ.map (X 0)) Set.univ = 1 := by rw [h]; exact measure_univ
    rwa [Measure.map_apply (hX 0) MeasurableSet.univ, Set.preimage_univ] at this
  set F : (Fin (n+1) → ℝ) → ENNReal := fun x => ∏ i, cauchyPDF 0 γ (x i) with hF
  have hP : Measure.pi (fun _ : Fin (n+1) => cauchyMeasure 0 γ) = volume.withDensity F := by
    refine Measure.pi_eq (μ := fun _ : Fin (n+1) => cauchyMeasure 0 γ) (fun s hs => ?_)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
    have e1 : ∀ x : Fin (n+1) → ℝ, F x = ENNReal.ofReal (∏ i, cauchyPDFReal 0 γ (x i)) := by
      intro x
      simp only [hF, cauchyPDF_def]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn _)]
    simp_rw [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_fintype_prod_eq_prod (fun _ => cauchyPDFReal 0 γ),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => hnn x))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [cauchyMeasure_of_scale_ne_zero 0 hγ0, withDensity_apply _ (hs i),
        ofReal_integral_eq_lintegral_ofReal]
      · rfl
      · exact (integrable_cauchyPDFReal 0).restrict
      · exact Filter.Eventually.of_forall hnn
    · exact Integrable.fintype_prod (f := fun _ => cauchyPDFReal 0 γ)
        (fun i => (integrable_cauchyPDFReal 0).restrict)
    · exact Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hnn _))
  have hY : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hX
  have hmap : μ.map (fun ω i => X i ω) = Measure.pi (fun _ : Fin (n+1) => cauchyMeasure 0 γ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).1 hind]
    simp_rw [hlaw]
  have hB : MeasurableSet (below (m := n+1) a) := by
    have : below (m := n+1) a = ⋂ k, {x | partialSum x k ≤ a} := by
      ext x; simp [below]
    rw [this]
    refine MeasurableSet.iInter (fun k => measurableSet_le ?_ measurable_const)
    unfold partialSum
    exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hset : {ω | runningMax (fun i => X i ω) ≤ a} = (fun ω i => X i ω) ⁻¹' below a := by
    ext ω
    simp [runningMax, below, Finset.sup'_le_iff]
  rw [hset, ← map_measureReal_apply hY hB, hmap, hP, measureReal_def,
    withDensity_apply _ hB, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine lintegral_congr (fun x => ?_)
    simp only [hF, cauchyPDF_def]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn _)]
  · exact Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hnn _))
  · exact (Finset.measurable_prod _ (fun i _ => (measurable_cauchyPDFReal 0 γ).comp
      (measurable_pi_apply i))).aestronglyMeasurable
