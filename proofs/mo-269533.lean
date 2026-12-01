import OMAStatements.S_mo_269533

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace OMA

private theorem weakSpace_t35 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    T35Space (WeakSpace ℝ X) := by
  refine @T35Space.mk _ _ inferInstance ?_
  exact completelyRegularSpace_induced
    (inferInstance : CompletelyRegularSpace (StrongDual ℝ X → ℝ))
    (fun x y => (topDualPairing ℝ X).flip x y)

/-- The restriction to a metrizable compact set extends with the same bound. -/
private theorem extend_on_compact {A : Type*} [TopologicalSpace A] [T35Space A]
    {K : Set A} (hK : IsCompact K) [TopologicalSpace.MetrizableSpace K] {f : A → ℝ}
    (hf : SeqContinuous f) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : A →ᵇ ℝ, EqOn g f K ∧ ∀ x, ‖g x‖ ≤ C := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : C(A, StoneCech A) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have he : IsClosedEmbedding (fun x : K => e x) :=
    (e.continuous.comp continuous_subtype_val).isClosedEmbedding
      (injective_stoneCechUnit_of_t35Space.comp Subtype.val_injective)
  have hfK : Continuous (fun x : K => f x) := by
    apply SeqContinuous.continuous
    intro u x hu
    exact hf (continuous_subtype_val.continuousAt.tendsto.comp hu)
  let fK : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hfK⟩
  obtain ⟨g, hgnorm, hge⟩ := fK.exists_extension_norm_eq_of_isClosedEmbedding he
  refine ⟨g.compContinuous e, fun x hx => congrFun hge ⟨x, hx⟩, fun x => ?_⟩
  have hfnorm : ‖fK‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr fun x => hbound x
  exact (g.norm_coe_le_norm (e x)).trans (hgnorm.le.trans hfnorm)

/-- Inner regularity and separation of disjoint compact sets pass the complement bound to the limit. -/
private theorem limit_measure_compl_le {A : Type*} [TopologicalSpace A] [T35Space A]
    [MeasurableSpace A] [OpensMeasurableSpace A] (μs : ℕ → ProbabilityMeasure A)
    (μ : ProbabilityMeasure A) [Measure.InnerRegular (μ : Measure A)]
    (hweak : ∀ g : A →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(μs n : Measure A)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure A))))
    {K : Set A} (hK : IsCompact K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμs : ∀ n, (μs n : Measure A) Kᶜ ≤ ENNReal.ofReal δ) :
    (μ : Measure A) Kᶜ ≤ ENNReal.ofReal δ := by
  by_contra! hlarge
  have hKm := hK.isClosed.measurableSet.compl
  obtain ⟨L, hLK, hL, hLmass⟩ := hKm.exists_lt_isCompact hlarge
  let e : C(A, StoneCech A) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have hdisj : Disjoint (e '' K) (e '' L) :=
    disjoint_image_of_injective injective_stoneCechUnit_of_t35Space
      (Set.disjoint_left.mpr fun x hxK hxL => hLK hxL hxK)
  obtain ⟨u, huK, huL, hu01⟩ := exists_continuous_zero_one_of_isClosed
    (hK.image e.continuous).isClosed (hL.image e.continuous).isClosed hdisj
  let g : A →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact u).compContinuous e
  have hgK : ∀ x ∈ K, g x = 0 := fun x hx => huK (mem_image_of_mem e hx)
  have hgL : ∀ x ∈ L, g x = 1 := fun x hx => huL (mem_image_of_mem e hx)
  have hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x => hu01 (e x)
  have hupper (n : ℕ) : (∫ x, g x ∂(μs n : Measure A)) ≤ δ := by
    calc
      (∫ x, g x ∂(μs n : Measure A)) ≤ ∫ x, Kᶜ.indicator (1 : A → ℝ) x ∂(μs n : Measure A) := by
        apply integral_mono (g.integrable _) ((integrable_const (1 : ℝ)).indicator hKm)
        intro x
        by_cases hx : x ∈ K
        · rw [hgK x hx, indicator_of_notMem (show x ∉ Kᶜ from notMem_compl_iff.mpr hx)]
        · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
          exact (hg01 x).2
      _ = (μs n : Measure A).real Kᶜ := integral_indicator_one hKm
      _ ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ (hμs n)
  have hlower : (μ : Measure A).real L ≤ ∫ x, g x ∂(μ : Measure A) := by
    rw [← integral_indicator_one hL.isClosed.measurableSet]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hL.isClosed.measurableSet)
      (g.integrable _)
    intro x
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx, hgL x hx]
    · rw [indicator_of_notMem hx]
      exact (hg01 x).1
  have hLlarge : δ < (μ : Measure A).real L := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hδ] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top (μ : Measure A) L)).mpr hLmass
  exact hLlarge.not_ge (hlower.trans (le_of_tendsto' (hweak g) hupper))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_269533.main := by
  intro X _ _ _ _ W μs μ hreg hweak htight f C hmeas hseq hbound
  let : MeasurableSpace W := borel W
  have : T35Space W := weakSpace_t35 X
  have : BorelSpace W := ⟨rfl⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound (0 : W))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 4 / (2 * C + 1)
  have hden : 0 < 2 * C + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hscale : δ * (2 * C + 1) = ε / 4 := div_mul_cancel₀ _ hden.ne'
  have herror : δ * (2 * C) ≤ ε / 4 := by
    calc
      δ * (2 * C) ≤ δ * (2 * C + 1) := by
        gcongr
        linarith
      _ = ε / 4 := hscale
  obtain ⟨K, hK, hKmet, hμs⟩ := htight δ hδ
  have hμ := limit_measure_compl_le μs μ hweak hK hδ.le hμs
  obtain ⟨g, hfg, hgbound⟩ := extend_on_compact hK hseq hC hbound
  have herr (ν : Measure W) [IsFiniteMeasure ν] (hν : ν Kᶜ ≤ ENNReal.ofReal δ) :
      dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ ε / 4 := by
    have hfint : Integrable f ν := Integrable.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall hbound)
    have hgint : Integrable (⇑g) ν := g.integrable ν
    have hdiff (x : W) : ‖f x - g x‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hbound x, hgbound x])
    have hset : (∫ x in K, f x - g x ∂ν) = 0 := by
      calc
        (∫ x in K, f x - g x ∂ν) = ∫ _ in K, (0 : ℝ) ∂ν :=
          setIntegral_congr_fun hK.isClosed.measurableSet fun x hx =>
            sub_eq_zero.mpr (hfg hx).symm
        _ = 0 := integral_zero W ℝ
    have h := norm_integral_sub_setIntegral_le (Eventually.of_forall hdiff)
      hK.isClosed.measurableSet (hfint.sub hgint)
    rw [hset, sub_zero, integral_sub hfint hgint] at h
    rw [dist_eq_norm]
    exact h.trans ((mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hδ.le hν)
      (by positivity)).trans herror)
  filter_upwards [Metric.tendsto_nhds.mp (hweak g) (ε / 2) (by positivity)] with n hn
  have hn' := herr (μs n : Measure W) (hμs n)
  have hμ' := herr (μ : Measure W) hμ
  rw [dist_comm] at hμ'
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

