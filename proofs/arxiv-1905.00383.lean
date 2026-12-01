import OMAStatements.S_arxiv_1905_00383

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  classical
  intro Ω m₀ μ hμ F G E A H hF hG hE hH _ _ htrace
  let K := G ⊔ MeasurableSpace.generateFrom {E}
  let f := (H ∩ E).indicator (fun _ => (1 : ℝ))
  change A.indicator (μ[μ[f | K] | F]) =ᵐ[μ] A.indicator (μ[f | F])
  have hK : K ≤ m₀ := by
    refine sup_le hG (MeasurableSpace.generateFrom_le ?_)
    intro S hS
    rwa [Set.mem_singleton_iff.mp hS]
  have hEK : MeasurableSet[K] E := by
    simpa only [Set.univ_inter] using htrace univ MeasurableSet.univ
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hH.inter hE)
  have hfs : E.indicator f = f := by
    change E.indicator ((H ∩ E).indicator _) = (H ∩ E).indicator _
    rw [Set.indicator_indicator, inter_eq_right.mpr inter_subset_right]
  have hgs : μ[f | K] =ᵐ[μ] E.indicator (μ[f | K]) := by
    simpa only [hfs] using condExp_indicator hf hEK
  have hiter : μ[μ[f | K] | F] =ᵐ[μ] μ[f | F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hF hf
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro S hS _
    calc
      ∫ x in S, (μ[μ[f | K] | F]) x ∂μ = ∫ x in S, (μ[f | K]) x ∂μ :=
        setIntegral_condExp hF integrable_condExp hS
      _ = ∫ x in S, E.indicator (μ[f | K]) x ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hgs)
      _ = ∫ x in S ∩ E, (μ[f | K]) x ∂μ := setIntegral_indicator hE
      _ = ∫ x in S ∩ E, f x ∂μ := setIntegral_condExp hK hf (htrace S hS)
      _ = ∫ x in S, f x ∂μ := by rw [← setIntegral_indicator hE, hfs]
  filter_upwards [hiter] with x hx
  simp only [Set.indicator_apply, hx]
