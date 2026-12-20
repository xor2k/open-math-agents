import OMAStatements.S_mo_375124
import Mathlib

namespace OMA_Helpers

open MeasureTheory Set OMA.S_mo_375124
open scoped ENNReal

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y}

lemma map_inj (hf : MeasurableEmbedding f) {μ ν : Measure X} (h : μ.map f = ν.map f) :
    μ = ν := by
  rw [← hf.comap_map μ, ← hf.comap_map ν, h]

lemma ac_iff (hf : MeasurableEmbedding f) {μ m : Measure X} : μ.map f ≪ m.map f ↔ μ ≪ m := by
  refine ⟨fun h => ?_, fun h => hf.absolutelyContinuous_map h⟩
  intro s hs
  obtain ⟨t, hst, ht, hmt⟩ := exists_measurable_superset_of_null hs
  have h1 : m.map f (f '' t) = 0 := by
    rw [hf.map_apply, hf.injective.preimage_image]; exact hmt
  have h2 := h h1
  rw [hf.map_apply, hf.injective.preimage_image] at h2
  exact measure_mono_null hst h2

lemma lift (hf : MeasurableEmbedding f) {ν : Measure Y} {m : Measure X} (h : ν ≪ m.map f) :
    ∃ ν' : Measure X, ν'.map f = ν := by
  refine ⟨ν.comap f, ?_⟩
  rw [hf.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply h.ae_le
  exact (hf.ae_map_iff (p := fun y => y ∈ range f)).2
    (Filter.Eventually.of_forall (fun x => mem_range_self x))

lemma lift_pair (hf : MeasurableEmbedding f) {ρ : Measure (Y × Y)} {μ ν : Measure X}
    (h : Coupling ρ (μ.map f) (ν.map f)) : ∃ π : Measure (X × X), π.map (Prod.map f f) = ρ := by
  have hF : MeasurableEmbedding (Prod.map f f) := hf.prodMap hf
  refine ⟨ρ.comap (Prod.map f f), ?_⟩
  rw [hF.map_comap, range_prodMap]
  apply Measure.restrict_eq_self_of_ae_mem
  have h1 : ∀ᵐ z ∂ρ, z.1 ∈ range f := by
    refine ae_of_ae_map (p := fun y => y ∈ range f) measurable_fst.aemeasurable ?_
    rw [h.1]
    exact (hf.ae_map_iff (p := fun y => y ∈ range f)).2
      (Filter.Eventually.of_forall (fun x => mem_range_self x))
  have h2 : ∀ᵐ z ∂ρ, z.2 ∈ range f := by
    refine ae_of_ae_map (p := fun y => y ∈ range f) measurable_snd.aemeasurable ?_
    rw [h.2]
    exact (hf.ae_map_iff (p := fun y => y ∈ range f)).2
      (Filter.Eventually.of_forall (fun x => mem_range_self x))
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

lemma coupling_iff (hf : MeasurableEmbedding f) {π : Measure (X × X)} {μ ν : Measure X} :
    Coupling (π.map (Prod.map f f)) (μ.map f) (ν.map f) ↔ Coupling π μ ν := by
  have hF : Measurable (Prod.map f f) := (hf.prodMap hf).measurable
  have e1 : (π.map (Prod.map f f)).map Prod.fst = (π.map Prod.fst).map f := by
    rw [Measure.map_map measurable_fst hF, Measure.map_map hf.measurable measurable_fst]; rfl
  have e2 : (π.map (Prod.map f f)).map Prod.snd = (π.map Prod.snd).map f := by
    rw [Measure.map_map measurable_snd hF, Measure.map_map hf.measurable measurable_snd]; rfl
  unfold Coupling
  rw [e1, e2]
  constructor
  · rintro ⟨a, b⟩; exact ⟨map_inj hf a, map_inj hf b⟩
  · rintro ⟨a, b⟩; rw [a, b]; exact ⟨rfl, rfl⟩

lemma cost_map (hf : MeasurableEmbedding f) (hi : Isometry f) (π : Measure (X × X)) :
    cost (π.map (Prod.map f f)) = cost π := by
  unfold cost
  rw [(hf.prodMap hf).lintegral_map]
  simp [hi.edist_eq]

lemma w2_map (hf : MeasurableEmbedding f) (hi : Isometry f) (μ ν : Measure X) :
    w2sq (μ.map f) (ν.map f) = w2sq μ ν := by
  unfold w2sq
  apply le_antisymm
  · refine le_iInf (fun π => ?_)
    refine (iInf_le _ ⟨π.val.map (Prod.map f f), (coupling_iff hf).2 π.2⟩).trans ?_
    rw [cost_map hf hi]
  · refine le_iInf (fun ρ => ?_)
    obtain ⟨π, hπ⟩ := lift_pair hf ρ.2
    have hc : Coupling π μ ν := (coupling_iff hf).1 (by rw [hπ]; exact ρ.2)
    refine (iInf_le _ ⟨π, hc⟩).trans ?_
    exact le_of_eq (by rw [← hπ, cost_map hf hi])

lemma P2_iff (hf : MeasurableEmbedding f) (hi : Isometry f) (μ : Measure X) :
    P2 (μ.map f) ↔ P2 μ := by
  have hp : IsProbabilityMeasure (μ.map f) ↔ IsProbabilityMeasure μ := by
    constructor
    · intro h; constructor
      have := h.measure_univ
      rwa [hf.map_apply, preimage_univ] at this
    · intro h; exact Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  unfold P2
  rw [hp]
  constructor
  · rintro ⟨h, y, hy⟩
    refine ⟨h, ?_⟩
    have : Nonempty X := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := h.measure_univ
      rw [univ_eq_empty_iff.mpr hne, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨x⟩ := this
    refine ⟨x, ?_⟩
    rw [hf.memLp_map_measure_iff] at hy
    have hy' : MemLp (fun z => dist y (f z)) 2 μ := hy
    have h2 : MemLp (fun z => dist (f x) y + dist y (f z)) 2 μ :=
      (memLp_const (dist (f x) y)).add hy'
    refine h2.mono (by fun_prop : Continuous fun z => dist x z).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun z => ?_)
    rw [Real.norm_of_nonneg dist_nonneg,
      Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg), ← hi.dist_eq x z]
    exact dist_triangle _ _ _
  · rintro ⟨h, x, hx⟩
    refine ⟨h, f x, ?_⟩
    rw [hf.memLp_map_measure_iff]
    simpa [Function.comp_def, hi.dist_eq] using hx

lemma renyi_map (hf : MeasurableEmbedding f) (D : ℝ) {μ m : Measure X} [SigmaFinite m]
    [IsFiniteMeasure μ] (h : μ ≪ m) : renyi D (μ.map f) (m.map f) = renyi D μ m := by
  unfold renyi invDensity
  rw [hf.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [h.ae_le (hf.rnDeriv_map μ m)] with x hx
  rw [hx]

lemma dist_map (hf : MeasurableEmbedding f) (hi : Isometry f) (K D : ℝ) (t : Time)
    {μ ν m : Measure X} [SigmaFinite m] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Measure (X × X)} (hc : Coupling π μ ν) (hμ : μ ≪ m) (hν : ν ≪ m) :
    distortion K D t (μ.map f) (ν.map f) (m.map f) (π.map (Prod.map f f)) =
      distortion K D t μ ν m π := by
  unfold distortion invDensity
  rw [(hf.prodMap hf).lintegral_map]
  apply lintegral_congr_ae
  have h1 : ∀ᵐ z ∂π, (μ.map f).rnDeriv (m.map f) (f z.1) = μ.rnDeriv m z.1 := by
    refine ae_of_ae_map (p := fun x => (μ.map f).rnDeriv (m.map f) (f x) = μ.rnDeriv m x)
      measurable_fst.aemeasurable ?_
    rw [hc.1]
    exact hμ.ae_le (hf.rnDeriv_map μ m)
  have h2 : ∀ᵐ z ∂π, (ν.map f).rnDeriv (m.map f) (f z.2) = ν.rnDeriv m z.2 := by
    refine ae_of_ae_map (p := fun x => (ν.map f).rnDeriv (m.map f) (f x) = ν.rnDeriv m x)
      measurable_snd.aemeasurable ?_
    rw [hc.2]
    exact hν.ae_le (hf.rnDeriv_map ν m)
  filter_upwards [h1, h2] with z a b
  simp only [Prod.map_fst, Prod.map_snd, hi.dist_eq, a, b]

end OMA_Helpers

open MeasureTheory OMA.S_mo_375124 in
theorem OMA.solution : type_of% @OMA.S_mo_375124.main := by
  intro X Y _ _ _ _ _ _ f hi hf m _ K N hN
  constructor
  · intro h μ ν hμ hν hμm hνm
    obtain ⟨μ', rfl⟩ := OMA_Helpers.lift hf hμm
    obtain ⟨ν', rfl⟩ := OMA_Helpers.lift hf hνm
    rw [OMA_Helpers.P2_iff hf hi] at hμ hν
    rw [OMA_Helpers.ac_iff hf] at hμm hνm
    haveI := hμ.1; haveI := hν.1
    obtain ⟨π, γ, hc, hcost, h0, h1, hγ, hw, hd⟩ := h μ' ν' hμ hν hμm hνm
    refine ⟨π.map (Prod.map f f), fun t => (γ t).map f, (OMA_Helpers.coupling_iff hf).2 hc,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [OMA_Helpers.cost_map hf hi, OMA_Helpers.w2_map hf hi, hcost]
    · show (γ 0).map f = _; rw [h0]
    · show (γ 1).map f = _; rw [h1]
    · intro t
      exact ⟨(OMA_Helpers.P2_iff hf hi _).2 (hγ t).1, (OMA_Helpers.ac_iff hf).2 (hγ t).2⟩
    · intro s t
      show w2sq ((γ s).map f) ((γ t).map f) = _
      rw [OMA_Helpers.w2_map hf hi, OMA_Helpers.w2_map hf hi, hw]
    · intro t D hD
      haveI := (hγ t).1.1
      show _ ≤ renyi D ((γ t).map f) _
      rw [OMA_Helpers.dist_map hf hi K D t hc hμm hνm, OMA_Helpers.renyi_map hf D (hγ t).2]
      exact hd t D hD
  · intro h μ ν hμ hν hμm hνm
    haveI := hμ.1; haveI := hν.1
    obtain ⟨ρ, Γ, hc, hcost, h0, h1, hγ, hw, hd⟩ := h (μ.map f) (ν.map f)
      ((OMA_Helpers.P2_iff hf hi _).2 hμ) ((OMA_Helpers.P2_iff hf hi _).2 hν)
      ((OMA_Helpers.ac_iff hf).2 hμm) ((OMA_Helpers.ac_iff hf).2 hνm)
    obtain ⟨π, rfl⟩ := OMA_Helpers.lift_pair hf hc
    have hex : ∀ t, ∃ μ' : Measure X, μ'.map f = Γ t := fun t => OMA_Helpers.lift hf (hγ t).2
    choose γ hγe using hex
    have hΓ : Γ = fun t => (γ t).map f := funext fun t => (hγe t).symm
    subst hΓ
    beta_reduce at hγ hw hd h0 h1
    have hc' := (OMA_Helpers.coupling_iff hf).1 hc
    refine ⟨π, γ, hc', ?_, OMA_Helpers.map_inj hf h0, OMA_Helpers.map_inj hf h1, ?_, ?_, ?_⟩
    · rw [← OMA_Helpers.cost_map hf hi, hcost, OMA_Helpers.w2_map hf hi]
    · intro t
      exact ⟨(OMA_Helpers.P2_iff hf hi _).1 (hγ t).1, (OMA_Helpers.ac_iff hf).1 (hγ t).2⟩
    · intro s t
      have := hw s t
      simp only [OMA_Helpers.w2_map hf hi] at this
      exact this
    · intro t D hD
      have hγt : γ t ≪ m := (OMA_Helpers.ac_iff hf).1 (hγ t).2
      haveI := ((OMA_Helpers.P2_iff hf hi _).1 (hγ t).1).1
      have := hd t D hD
      rw [OMA_Helpers.dist_map hf hi K D t hc' hμm hνm, OMA_Helpers.renyi_map hf D hγt] at this
      exact this
