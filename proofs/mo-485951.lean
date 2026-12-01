import OMAStatements.S_mo_485951

open MeasureTheory Set Filter

/-- Every atomless real probability measure is the pushforward of Lebesgue measure on `(0, 1)`
under a measurable embedding given by the quantile function of its cumulative distribution
function. -/
theorem OMA.solution : type_of% @OMA.S_mo_485951.main := by
  intro μ _ _
  let F : ℝ → ℝ := ProbabilityTheory.cdf μ
  have hF_mono : Monotone F := ProbabilityTheory.monotone_cdf μ
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x =>
      continuousAt_iff_continuous_left_right.mpr ⟨?_, (ProbabilityTheory.cdf μ).right_continuous x⟩
    refine continuousWithinAt_Iio_iff_Iic.mp ?_
    have h1 : Function.leftLim F x ≤ F x := hF_mono.leftLim_le le_rfl
    have hsing : ENNReal.ofReal (F x - Function.leftLim F x) = 0 := by
      rw [← (ProbabilityTheory.cdf μ).measure_singleton x, ProbabilityTheory.measure_cdf μ,
        measure_singleton]
    have h2 : F x ≤ Function.leftLim F x := by linarith [ENNReal.ofReal_eq_zero.mp hsing]
    have heq : Function.leftLim F x = F x := le_antisymm h1 h2
    have ht := hF_mono.tendsto_leftLim x
    rw [heq] at ht
    exact ht
  let q : Ioo (0 : ℝ) 1 → ℝ := fun t => sInf {x : ℝ | (t : ℝ) ≤ F x}
  have hS_nonempty : ∀ t : Ioo (0 : ℝ) 1, {x : ℝ | (t : ℝ) ≤ F x}.Nonempty := fun t => by
    obtain ⟨x, hx⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds t.2.2)).exists
    exact ⟨x, le_of_lt hx⟩
  have hS_bdd : ∀ t : Ioo (0 : ℝ) 1, BddBelow {x : ℝ | (t : ℝ) ≤ F x} := fun t => by
    obtain ⟨M, hM⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds t.2.1)).exists
    refine ⟨M, fun y hy => ?_⟩
    exact le_of_lt (hF_mono.reflect_lt (lt_of_lt_of_le hM hy))
  have hFq : ∀ t : Ioo (0 : ℝ) 1, F (q t) = (t : ℝ) := fun t => by
    have hclosed : IsClosed {x : ℝ | (t : ℝ) ≤ F x} := isClosed_Ici.preimage hF_cont
    have hmem : q t ∈ {x : ℝ | (t : ℝ) ≤ F x} :=
      hclosed.csInf_mem (hS_nonempty t) (hS_bdd t)
    have hle : F (q t) ≤ (t : ℝ) := by
      by_contra hlt
      have hlt' : (t : ℝ) < F (q t) := lt_of_not_ge hlt
      obtain ⟨ε, hε, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hF_cont.continuousAt.eventually (Ioi_mem_nhds hlt'))
      have hdist : dist (q t - ε / 2) (q t) < ε := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      have hy : (t : ℝ) < F (q t - ε / 2) := hball hdist
      have hle_inf : q t ≤ q t - ε / 2 := csInf_le (hS_bdd t) (le_of_lt hy)
      linarith
    exact le_antisymm hle hmem
  have hq_mono : Monotone q := fun t₁ t₂ ht =>
    csInf_le_csInf (hS_bdd t₁) (hS_nonempty t₂) fun x hx => le_trans (Subtype.coe_le_coe.mpr ht) hx
  have hq_inj : Function.Injective q := fun t₁ t₂ h => by
    apply Subtype.ext
    rw [← hFq t₁, ← hFq t₂, h]
  have hq_emb : MeasurableEmbedding q := by
    have : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
    exact hq_mono.measurable.measurableEmbedding hq_inj
  have hq_le_iff : ∀ (t : Ioo (0 : ℝ) 1) (x : ℝ), q t ≤ x ↔ (t : ℝ) ≤ F x := fun t x =>
    ⟨fun h => by rw [← hFq t]; exact hF_mono h, fun h => csInf_le (hS_bdd t) h⟩
  refine ⟨q, hq_emb, ?_⟩
  refine (Measure.ext_of_Iic μ (Measure.map q (volume.comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)))
    fun x => ?_).symm
  symm
  rw [Measure.map_apply hq_emb.measurable measurableSet_Iic,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hs)
      volume (hq_emb.measurable measurableSet_Iic)]
  have himg : Subtype.val '' (q ⁻¹' Iic x) = Ioo (0 : ℝ) 1 ∩ Iic (F x) := by
    ext u
    constructor
    · rintro ⟨⟨u', hu'⟩, hqu, rfl⟩
      exact ⟨hu', (hq_le_iff ⟨u', hu'⟩ x).mp hqu⟩
    · rintro ⟨hu', huF⟩
      exact ⟨⟨u, hu'⟩, (hq_le_iff ⟨u, hu'⟩ x).mpr huF, rfl⟩
  rw [himg, ← ProbabilityTheory.ofReal_cdf μ x]
  refine le_antisymm ?_ ?_
  · calc
      volume (Ioo (0 : ℝ) 1 ∩ Iic (F x)) ≤ volume (Ioc (0 : ℝ) (F x)) :=
        measure_mono fun u hu => ⟨hu.1.1, hu.2⟩
      _ = ENNReal.ofReal (F x) := by rw [Real.volume_Ioc, sub_zero]
  · calc
      ENNReal.ofReal (F x) = volume (Ioo (0 : ℝ) (F x)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Ioo (0 : ℝ) 1 ∩ Iic (F x)) :=
        measure_mono fun u hu => ⟨⟨hu.1, lt_of_lt_of_le hu.2 (ProbabilityTheory.cdf_le_one μ x)⟩,
          le_of_lt hu.2⟩
