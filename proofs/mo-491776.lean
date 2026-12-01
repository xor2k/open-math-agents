import OMAStatements.S_mo_491776

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_491776.main := by
  classical
  intro Ω _ P _ η f F G hη hf hLp hG hcont hpoint
  let I := Set.Icc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict I
  let S (k : ℕ) (ω : Ω) (x : ℝ) : ℝ := ∑ i ∈ Finset.range k, f i x * η i ω
  let clamp : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hclamp {x : ℝ} (hx : x ∈ I) : (clamp x : ℝ) = x :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
  have hclamp_cont : Continuous clamp := continuous_projIcc
  have hf_cont (i : ℕ) : ContinuousOn (f i) I := by
    obtain ⟨L, hL⟩ := hf i
    exact hL.continuousOn
  have hS_meas (k : ℕ) : Measurable (fun z : Ω × ℝ => S k z.1 (clamp z.2)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hc : Continuous (fun x : ℝ => f i (clamp x)) :=
      (continuousOn_iff_continuous_domRestrict.mp (hf_cont i)).comp hclamp_cont
    exact (hc.measurable.comp measurable_snd).mul ((hη i).comp measurable_fst)

  -- Replace the exceptional trajectories by zero on a measurable null set.
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hcont)
  have hgood : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hNnull)
  let H (ω : Ω) (x : ℝ) : ℝ := if ω ∈ N then 0 else G ω (clamp x)
  have hH_cont (ω : Ω) : Continuous (H ω) := by
    by_cases hω : ω ∈ N
    · simpa only [H, if_pos hω] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · have hGω : ContinuousOn (G ω) I := by
        by_contra hn
        exact hω (hNsub hn)
      have hc : Continuous (fun x : ℝ => G ω (clamp x)) :=
        (continuousOn_iff_continuous_domRestrict.mp hGω).comp hclamp_cont
      simpa only [H, if_neg hω] using hc
  have hH_meas : Measurable (fun z : Ω × ℝ => H z.1 z.2) := by
    have hm := measurable_uncurry_of_continuous_of_measurable
      (u := fun x ω => H ω x) hH_cont fun x =>
        Measurable.ite hNmeas measurable_const (hG (clamp x) (clamp x).property)
    exact hm.comp measurable_swap

  have hconv_meas : MeasurableSet {z : Ω × ℝ |
      Tendsto (fun k => S k z.1 (clamp z.2)) atTop (𝓝 (H z.1 z.2))} :=
    measurableSet_tendsto_fun hS_meas hH_meas
  have hpaths : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ,
      Tendsto (fun k => S k ω (clamp x)) atTop (𝓝 (H ω x)) := by
    apply (Measure.ae_ae_comm hconv_meas).mpr
    refine ae_of_all μ fun x => ?_
    filter_upwards [hgood, hpoint (clamp x) (clamp x).property] with ω hω hx
    simpa only [H, if_neg hω] using hx

  filter_upwards [hLp, hpaths] with ω hLpω hpath
  refine ⟨H ω, (hH_cont ω).continuousOn, ?_⟩
  have hS_ae (k : ℕ) : AEStronglyMeasurable (S k ω) μ := by
    have hc : ContinuousOn (S k ω) I :=
      continuousOn_finsetSum _ fun i _ => (hf_cont i).mul continuousOn_const
    exact hc.aestronglyMeasurable measurableSet_Icc
  have hmeasure : TendstoInMeasure μ (fun k => S k ω) atTop (F ω) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      hS_ae hLpω.1.aestronglyMeasurable hLpω.2
  obtain ⟨ns, hns, hsub⟩ := hmeasure.exists_seq_tendsto_ae
  have hI : ∀ᵐ x ∂μ, x ∈ I := ae_restrict_mem measurableSet_Icc
  filter_upwards [hI, hsub, hpath] with x hx hF hH
  rw [hclamp hx] at hH
  exact tendsto_nhds_unique hF (hH.comp hns.tendsto_atTop)
