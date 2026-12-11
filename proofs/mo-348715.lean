import OMAStatements.S_mo_348715

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace OMA.Mo348715

open OMA.S_mo_348715

universe u

variable {E : Type u} [MetricSpace E] [SecondCountableTopology E]

private abbrev BasisIndex (E : Type u) [TopologicalSpace E] [SecondCountableTopology E] :=
  Finset (countableBasis E)

private def closedSet (s : BasisIndex E) : Set E :=
  ⋂ U ∈ (s : Set (countableBasis E)), (U.1 : Set E)ᶜ

private lemma closedSet_isClosed (s : BasisIndex E) : IsClosed (closedSet s) :=
  isClosed_biInter fun U _ => (isOpen_of_mem_countableBasis U.2).isClosed_compl

private lemma closedSet_piSystem : IsPiSystem (range (closedSet (E := E))) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  exact ⟨s ∪ t, by simp only [closedSet, Finset.coe_union, biInter_union]⟩

private abbrev TestIndex (E : Type u) [TopologicalSpace E] [SecondCountableTopology E] :=
  BasisIndex E × ℕ

private lemma radius_pos (n : ℕ) : 0 < (1 : ℝ) / (n + 1) := by positivity

private noncomputable def test (i : TestIndex E) : BoundedContinuousFunction E ℝ :=
  (thickenedIndicator (radius_pos i.2) (closedSet i.1)).comp
    NNReal.toReal NNReal.isometry_coe.lipschitz

variable [MeasurableSpace E] [BorelSpace E]

private lemma closedSet_generate :
    ‹MeasurableSpace E› = MeasurableSpace.generateFrom (range (closedSet (E := E))) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := E), (isBasis_countableBasis E).borel_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    apply MeasurableSet.of_compl
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{⟨U, hU⟩}, by simp [closedSet]⟩
  · rintro _ ⟨s, rfl⟩
    exact (closedSet_isClosed s).measurableSet

private noncomputable def avg (i : TestIndex E) (μ : ProbabilityMeasure E) : ℝ :=
  ∫ x, test i x ∂μ.toMeasure

omit [BorelSpace E] in
private lemma avg_bound (i : TestIndex E) (μ : ProbabilityMeasure E) : ‖avg i μ‖ ≤ 1 := by
  have h : ∀ x : E, ‖test i x‖ ≤ 1 := by
    intro x
    change ‖((thickenedIndicator (radius_pos i.2) (closedSet i.1) x : ℝ≥0) : ℝ)‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast thickenedIndicator_le_one (radius_pos i.2) (closedSet i.1) x
  simpa [avg, measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (ae_of_all _ h))

private lemma avg_separates {μ ν : ProbabilityMeasure E}
    (h : ∀ i : TestIndex E, avg i μ = avg i ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ closedSet_generate closedSet_piSystem ?_ (by simp)
  rintro _ ⟨s, rfl⟩
  have ht (ρ : ProbabilityMeasure E) :
      Tendsto (fun n => avg (s, n) ρ) atTop (𝓝 (ρ.toMeasure.real (closedSet s))) :=
    tendsto_integral_thickenedIndicator_of_isClosed ρ.toMeasure (closedSet_isClosed s)
      radius_pos tendsto_one_div_add_atTop_nhds_zero_nat
  have he : μ.toMeasure.real (closedSet s) = ν.toMeasure.real (closedSet s) :=
    tendsto_nhds_unique (ht μ) (by simpa only [h] using ht ν)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

private lemma avg_mixture (i : TestIndex E) (μ ν : ProbabilityMeasure E)
    (a b : ℝ≥0) (hab : a + b = 1) :
    avg i (mixture a b hab μ ν) = (a : ℝ) * avg i μ + (b : ℝ) * avg i ν := by
  change (∫ x, test i x ∂((a : ℝ≥0∞) • μ.toMeasure + (b : ℝ≥0∞) • ν.toMeasure)) = _
  rw [integral_add_measure
    (((test i).integrable μ.toMeasure).smul_measure ENNReal.coe_ne_top)
    (((test i).integrable ν.toMeasure).smul_measure ENNReal.coe_ne_top)]
  rw [integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul, avg]

private lemma pythagorean_of_min {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hv : Convex ℝ K) {θ p : F} (hp : p ∈ K)
    (hm : ∀ w ∈ K, dist θ p ≤ dist θ w) :
    ∀ w ∈ K, dist p θ ^ 2 + dist w p ^ 2 ≤ dist w θ ^ 2 := by
  let _ : Nonempty K := ⟨⟨p, hp⟩⟩
  have hb : BddBelow (range fun w : K => ‖θ - w.1‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hl : ‖θ - p‖ ≤ ⨅ w : K, ‖θ - w.1‖ := by
    apply le_ciInf
    intro w
    simpa only [dist_eq_norm] using hm w.1 w.2
  have hnorm := le_antisymm hl (ciInf_le hb (⟨p, hp⟩ : K))
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp hnorm
  intro w hw
  have hle := hinner w hw
  have he : (θ - p) - (w - p) = θ - w := by abel
  have hs := norm_sub_sq_real (θ - p) (w - p)
  rw [he] at hs
  rw [dist_comm p θ, dist_comm w θ]
  simp only [dist_eq_norm]
  linarith only [hle, hs]

section Hilbert

variable [Encodable (TestIndex E)]

private abbrev H (E : Type u) [TopologicalSpace E] [SecondCountableTopology E] :=
  lp (fun _ : TestIndex E => ℝ) 2

private noncomputable def weight (i : TestIndex E) : ℝ :=
  (1 / 2) ^ Encodable.encode i

omit [MeasurableSpace E] [BorelSpace E] in
private lemma weight_pos (i : TestIndex E) : 0 < weight i := by
  unfold weight
  positivity

private noncomputable def coord (i : TestIndex E) (μ : ProbabilityMeasure E) : ℝ :=
  Real.sqrt (weight i) * avg i μ

omit [BorelSpace E] in
private lemma coord_sq (i : TestIndex E) (μ : ProbabilityMeasure E) :
    (coord i μ) ^ 2 = weight i * (avg i μ) ^ 2 := by
  rw [coord, mul_pow, Real.sq_sqrt (weight_pos i).le]

private noncomputable def embed (μ : ProbabilityMeasure E) : H E :=
  ⟨fun i => coord i μ, by
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    apply (memℓp_gen_iff (p := 2) (by rw [htwo]; norm_num)).2
    simp only [htwo, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (summable_geometric_two_encode (ι := TestIndex E))
    change (coord i μ) ^ 2 ≤ weight i
    rw [coord_sq]
    have hi : (avg i μ) ^ 2 ≤ 1 := by
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (avg_bound i μ) 2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (weight_pos i).le⟩

private lemma embed_injective : Function.Injective (embed (E := E)) := by
  intro μ ν h
  apply avg_separates
  intro i
  have he := congrArg (fun x : H E => x i) h
  change Real.sqrt (weight i) * avg i μ = Real.sqrt (weight i) * avg i ν at he
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (weight_pos i)).ne' he

private lemma embed_mixture (μ ν : ProbabilityMeasure E) (a b : ℝ≥0) (hab : a + b = 1) :
    embed (mixture a b hab μ ν) = (a : ℝ) • embed μ + (b : ℝ) • embed ν := by
  apply lp.ext
  funext i
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change coord i (mixture a b hab μ ν) = (a : ℝ) * coord i μ + (b : ℝ) * coord i ν
  simp only [coord, avg_mixture]
  ring

omit [MeasurableSpace E] [BorelSpace E] [Encodable (TestIndex E)] in
private lemma dist_sq_tsum (x y : H E) :
    dist x y ^ 2 = ∑' i : TestIndex E, (x i - y i) ^ 2 := by
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [htwo, Real.rpow_two, dist_eq_norm, lp.coeFn_sub, Pi.sub_apply,
    Real.norm_eq_abs, sq_abs] using
    (lp.norm_rpow_eq_tsum (p := 2) (by rw [htwo]; norm_num) (x - y))

private lemma continuous_dist_embed :
    Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      dist (embed p.1) (embed p.2)) := by
  have hterm (i : TestIndex E) : Continuous (avg i) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (test i)
  have hc : Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      ∑' i : TestIndex E, (coord i p.1 - coord i p.2) ^ 2) := by
    apply continuous_tsum (u := fun i => 4 * weight i)
    · intro i
      unfold coord
      exact ((continuous_const.mul ((hterm i).comp continuous_fst)).sub
        (continuous_const.mul ((hterm i).comp continuous_snd))).pow 2
    · exact (summable_geometric_two_encode (ι := TestIndex E)).mul_left 4
    · intro i p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), coord, coord, ← mul_sub,
        mul_pow, Real.sq_sqrt (weight_pos i).le, mul_comm 4]
      apply mul_le_mul_of_nonneg_left _ (weight_pos i).le
      have hh := (norm_sub_le (avg i p.1) (avg i p.2)).trans
        (add_le_add (avg_bound i p.1) (avg_bound i p.2))
      have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
      norm_num [Real.norm_eq_abs, sq_abs] at hs
      exact hs
  convert Real.continuous_sqrt.comp hc using 1
  funext p
  change dist (embed p.1) (embed p.2) =
    Real.sqrt (∑' i : TestIndex E, (embed p.1 i - embed p.2 i) ^ 2)
  rw [← dist_sq_tsum (embed p.1) (embed p.2), Real.sqrt_sq dist_nonneg]

private lemma convex_image {Q : Set (ProbabilityMeasure E)} (hQ : isConvex Q) :
    Convex ℝ (embed '' Q) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have h : a' + b' = 1 := by
    apply NNReal.coe_injective
    exact hab
  exact ⟨mixture a' b' h μ ν, hQ hμ hν a' b' h, embed_mixture μ ν a' b' h⟩

private lemma projection {Q : Set (ProbabilityMeasure E)} (θ : ProbabilityMeasure E)
    (hne : Q.Nonempty) (hc : IsCompact Q) (hv : isConvex Q) :
    ∃ p ∈ Q, ∀ μ ∈ Q,
      dist (embed p) (embed θ) ^ 2 + dist (embed μ) (embed p) ^ 2 ≤
        dist (embed μ) (embed θ) ^ 2 := by
  have hpair : Continuous (fun μ : ProbabilityMeasure E => (θ, μ)) :=
    continuous_const.prodMk continuous_id
  have hcont := (continuous_dist_embed (E := E)).comp hpair
  change Continuous (fun μ : ProbabilityMeasure E => dist (embed θ) (embed μ)) at hcont
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  have hm (w : H E) (hw : w ∈ embed '' Q) : dist (embed θ) (embed p) ≤ dist (embed θ) w := by
    obtain ⟨μ, hμ, rfl⟩ := hw
    exact isMinOn_iff.mp hmin μ hμ
  have hpy := pythagorean_of_min (convex_image hv) (mem_image_of_mem embed hp) hm
  exact ⟨p, hp, fun μ hμ => hpy (embed μ) (mem_image_of_mem embed hμ)⟩

end Hilbert

end OMA.Mo348715

open OMA.Mo348715 in
theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  intro E _ _ _ _ _
  let _ : Countable (countableBasis E) := (countable_countableBasis E).to_subtype
  let _ : Encodable (TestIndex E) := Encodable.ofCountable _
  refine ⟨MetricSpace.induced (embed (E := E)) embed_injective inferInstance, ?_⟩
  exact ⟨continuous_dist_embed, fun _ θ hne hc hv => projection θ hne hc hv⟩
