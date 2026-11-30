import OMAStatements.S_mo_304640
import Mathlib

namespace OMA.P_mo_304640

open MeasureTheory Set

variable {Ω β : Type*} [MeasurableSpace β]

/-- The product sigma algebra on Ω × β that uses the sub sigma algebra m on Ω. -/
abbrev mp (m : MeasurableSpace Ω) : MeasurableSpace (Ω × β) :=
  @Prod.instMeasurableSpace Ω β m _

/-- Measurable rectangles with an m measurable first side. -/
def rects (m : MeasurableSpace Ω) : Set (Set (Ω × β)) :=
  image2 (fun s t => s ×ˢ t) {s : Set Ω | MeasurableSet[m] s} {t : Set β | MeasurableSet t}

/-- The graph map of a random variable. -/
def gr (X : Ω → β) (ω : Ω) : Ω × β := (ω, X ω)

lemma setIntegral_condProb (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (S : Set Ω) (hS : MeasurableSet S)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    ∫ ω in A, OMA.S_mo_304640.condProb μ m S ω ∂μ = (μ (A ∩ S)).toReal := by
  unfold OMA.S_mo_304640.condProb
  rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hS) hA,
    setIntegral_indicator hS]
  simp [measureReal_def]

lemma integrable_condProb (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) : Integrable (OMA.S_mo_304640.condProb μ m S) μ :=
  integrable_condExp

lemma sm_condProb (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) : StronglyMeasurable[m] (OMA.S_mo_304640.condProb μ m S) :=
  stronglyMeasurable_condExp

/-- L1: the conditional bound on rectangles gives an integral bound. -/
lemma rect_bound (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (X Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (h : Ω → ℝ) (hhm : StronglyMeasurable[m] h) (hhi : Integrable h μ)
    (H : ∀ B : Set β, MeasurableSet B → ∀ᵐ ω ∂μ,
      |OMA.S_mo_304640.condProb μ m (X ⁻¹' B) ω - OMA.S_mo_304640.condProb μ m (Y ⁻¹' B) ω| ≤ h ω)
    (A : Set Ω) (hA : MeasurableSet[m] A) (B : Set β) (hB : MeasurableSet B) :
    |(μ (A ∩ X ⁻¹' B)).toReal - (μ (A ∩ Y ⁻¹' B)).toReal| ≤ ∫ ω in A, h ω ∂μ := by
  have hXB : MeasurableSet (X ⁻¹' B) := hX hB
  have hYB : MeasurableSet (Y ⁻¹' B) := hY hB
  rw [← setIntegral_condProb m μ hm _ hXB A hA, ← setIntegral_condProb m μ hm _ hYB A hA,
    ← integral_sub (integrable_condProb m μ _).integrableOn (integrable_condProb m μ _).integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_ae ?_ hhi.integrableOn ?_
  · exact ((integrable_condProb m μ _).sub (integrable_condProb m μ _)).abs.integrableOn
  · filter_upwards [H B hB] with ω hω using hω

/-- L4: an integral bound on every m measurable set gives the almost sure conditional bound. -/
lemma ae_bound (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (S T : Set Ω) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (h : Ω → ℝ) (hhm : StronglyMeasurable[m] h) (hhi : Integrable h μ)
    (hb : ∀ A : Set Ω, MeasurableSet[m] A →
      |(μ (A ∩ S)).toReal - (μ (A ∩ T)).toReal| ≤ ∫ ω in A, h ω ∂μ) :
    ∀ᵐ ω ∂μ, |OMA.S_mo_304640.condProb μ m S ω - OMA.S_mo_304640.condProb μ m T ω| ≤ h ω := by
  set d := fun ω => OMA.S_mo_304640.condProb μ m S ω - OMA.S_mo_304640.condProb μ m T ω with hd
  have hdm : StronglyMeasurable[m] d := (sm_condProb m μ S).sub (sm_condProb m μ T)
  have hdi : Integrable d μ := (integrable_condProb m μ S).sub (integrable_condProb m μ T)
  have hint : ∀ A : Set Ω, MeasurableSet[m] A →
      ∫ ω in A, d ω ∂μ = (μ (A ∩ S)).toReal - (μ (A ∩ T)).toReal := by
    intro A hA
    rw [hd, integral_sub (integrable_condProb m μ _).integrableOn
      (integrable_condProb m μ _).integrableOn, setIntegral_condProb m μ hm _ hS A hA,
      setIntegral_condProb m μ hm _ hT A hA]
  have h1 : ∀ᵐ ω ∂μ.trim hm, d ω ≤ h ω := by
    refine ae_le_of_forall_setIntegral_le (hdi.trim hm hdm) (hhi.trim hm hhm) ?_
    intro A hA _
    rw [← setIntegral_trim hm hdm hA, ← setIntegral_trim hm hhm hA, hint A hA]
    exact (le_abs_self _).trans (hb A hA)
  have h2 : ∀ᵐ ω ∂μ.trim hm, -d ω ≤ h ω := by
    refine ae_le_of_forall_setIntegral_le (hdi.neg.trim hm hdm.neg) (hhi.trim hm hhm) ?_
    intro A hA _
    rw [integral_neg, ← setIntegral_trim hm hdm hA, ← setIntegral_trim hm hhm hA, hint A hA]
    exact (neg_le_abs _).trans (hb A hA)
  filter_upwards [ae_of_ae_trim hm h1, ae_of_ae_trim hm h2] with ω h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- L5: conditional probabilities lie in [0, 1] almost surely. -/
lemma condProb_mem (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (S : Set Ω) (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, 0 ≤ OMA.S_mo_304640.condProb μ m S ω ∧ OMA.S_mo_304640.condProb μ m S ω ≤ 1 := by
  have hi : Integrable (S.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have h0 : 0 ≤ᵐ[μ] OMA.S_mo_304640.condProb μ m S :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : OMA.S_mo_304640.condProb μ m S ≤ᵐ[μ] μ[fun _ : Ω => (1 : ℝ) | m] :=
    condExp_mono hi (integrable_const _)
      (Filter.Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  rw [condExp_const hm] at h1
  filter_upwards [h0, h1] with ω a b using ⟨a, b⟩


open Function

/-- Partition form of a finite union of rectangles. -/
def PartForm (m : MeasurableSpace Ω) (G : Set (Ω × β)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (E : ι → Set Ω) (B : ι → Set β),
    (∀ i, MeasurableSet[m] (E i)) ∧ (∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on E) ∧
    (⋃ i, E i) = univ ∧ G = ⋃ i, E i ×ˢ B i

lemma partForm_rect (m : MeasurableSpace Ω) (G : Set (Ω × β)) (hG : G ∈ rects m) :
    PartForm m G := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hG
  refine ⟨Bool, inferInstance, fun b => if b then s else sᶜ, fun b => if b then t else ∅,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b; cases b
    · exact (show MeasurableSet[m] s from hs).compl
    · exact hs
  · intro b; cases b
    · exact MeasurableSet.empty
    · exact ht
  · intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact absurd rfl hab
  · ext ω; by_cases h : ω ∈ s
    · simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨true, by simpa using h⟩
    · simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨false, by simpa using h⟩
  · ext ⟨ω, b⟩
    simp only [mem_prod, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨true, by simpa using h1, by simpa using h2⟩
    · rintro ⟨c, h1, h2⟩
      cases c
      · simp at h2
      · exact ⟨by simpa using h1, by simpa using h2⟩

lemma partForm_sup (m : MeasurableSpace Ω) (G G' : Set (Ω × β)) (hG : PartForm m G)
    (hG' : PartForm m G') : PartForm m (G ⊔ G') := by
  obtain ⟨ι, _, E, B, hE, hB, hd, hc, rfl⟩ := hG
  obtain ⟨κ, _, E', B', hE', hB', hd', hc', rfl⟩ := hG'
  refine ⟨ι × κ, inferInstance, fun p => E p.1 ∩ E' p.2, fun p => B p.1 ∪ B' p.2,
    fun p => (hE p.1).inter (hE' p.2), fun p => (hB p.1).union (hB' p.2), ?_, ?_, ?_⟩
  · intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact (hd' h2).mono inter_subset_right inter_subset_right
    · exact (hd h1).mono inter_subset_left inter_subset_left
  · refine eq_univ_iff_forall.2 fun ω => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ ω)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc' ▸ mem_univ ω)
    exact mem_iUnion.2 ⟨(i, k), hi, hk⟩
  · ext ⟨ω, b⟩
    simp only [sup_eq_union, mem_union, mem_iUnion, mem_prod, mem_inter_iff, Prod.exists]
    constructor
    · rintro (⟨i, h1, h2⟩ | ⟨k, h1, h2⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hc' ▸ mem_univ ω)
        exact ⟨i, k, ⟨h1, hk⟩, Or.inl h2⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ ω)
        exact ⟨i, k, ⟨hi, h1⟩, Or.inr h2⟩
    · rintro ⟨i, k, ⟨h1, h1'⟩, h2 | h2⟩
      · exact Or.inl ⟨i, h1, h2⟩
      · exact Or.inr ⟨k, h1', h2⟩

lemma partForm_of_mem (m : MeasurableSpace Ω) (G : Set (Ω × β)) (hG : G ∈ supClosure (rects m)) :
    PartForm m G := by
  have : supClosure (rects m) ⊆ {G : Set (Ω × β) | PartForm m G} :=
    supClosure_min (fun G hG => partForm_rect m G hG)
      (fun G hG G' hG' => partForm_sup m G G' hG hG')
  exact this hG

/-- L2: the integral bound passes to finite unions of rectangles. -/
lemma union_bound (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (X Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (h : Ω → ℝ) (hhm : StronglyMeasurable[m] h) (hhi : Integrable h μ)
    (hR : ∀ A : Set Ω, MeasurableSet[m] A → ∀ B : Set β, MeasurableSet B →
      |(μ (A ∩ X ⁻¹' B)).toReal - (μ (A ∩ Y ⁻¹' B)).toReal| ≤ ∫ ω in A, h ω ∂μ)
    (G : Set (Ω × β)) (hG : G ∈ supClosure (rects m)) (A : Set Ω) (hA : MeasurableSet[m] A) :
    |(μ (A ∩ gr X ⁻¹' G)).toReal - (μ (A ∩ gr Y ⁻¹' G)).toReal| ≤ ∫ ω in A, h ω ∂μ := by
  obtain ⟨ι, _, E, B, hE, hB, hd, hc, rfl⟩ := partForm_of_mem m G hG
  have key : ∀ Z : Ω → β, A ∩ gr Z ⁻¹' (⋃ i, E i ×ˢ B i) = ⋃ i, (A ∩ E i) ∩ Z ⁻¹' B i := by
    intro Z; ext ω
    simp only [gr, mem_inter_iff, mem_preimage, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨h1, i, h2, h3⟩; exact ⟨i, ⟨h1, h2⟩, h3⟩
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩; exact ⟨h1, i, h2, h3⟩
  have hdisj : ∀ Z : Ω → β, Pairwise (Disjoint on fun i => (A ∩ E i) ∩ Z ⁻¹' B i) := by
    intro Z i j hij
    exact (hd hij).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  have hmeas : ∀ Z : Ω → β, Measurable Z → ∀ i, MeasurableSet ((A ∩ E i) ∩ Z ⁻¹' B i) :=
    fun Z hZ i => (hm _ (hA.inter (hE i))).inter (hZ (hB i))
  have hAU : A = ⋃ i, A ∩ E i := by rw [← inter_iUnion, hc, inter_univ]
  have hint : ∫ ω in A, h ω ∂μ = ∑ i, ∫ ω in A ∩ E i, h ω ∂μ := by
    conv_lhs => rw [hAU]
    exact integral_iUnion_fintype (fun i => hm _ (hA.inter (hE i)))
      (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
      (fun i => hhi.integrableOn)
  rw [← measureReal_def, ← measureReal_def, key, key,
    measureReal_iUnion_fintype (hdisj X) (hmeas X hX),
    measureReal_iUnion_fintype (hdisj Y) (hmeas Y hY), ← Finset.sum_sub_distrib, hint]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact hR _ (hA.inter (hE i)) _ (hB i)


lemma rects_isSetSemiring (m : MeasurableSpace Ω) : IsSetSemiring (rects (β := β) m) where
  empty_mem := ⟨∅, @MeasurableSet.empty Ω m, ∅, MeasurableSet.empty, by simp⟩
  inter_mem := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    exact ⟨s ∩ s', @MeasurableSet.inter Ω m _ _ hs hs', t ∩ t', ht.inter ht',
      (Set.prod_inter_prod).symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩
    refine ⟨{(s \ s') ×ˢ t, (s ∩ s') ×ˢ (t \ t')}, ?_, ?_, ?_⟩
    · intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨s \ s', @MeasurableSet.diff Ω m _ _ hs hs', t, ht, rfl⟩
      · exact ⟨s ∩ s', @MeasurableSet.inter Ω m _ _ hs hs', t \ t', ht.diff ht', rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton]
      refine PairwiseDisjoint.insert (pairwiseDisjoint_singleton _ _) ?_
      intro j hj _
      rw [mem_singleton_iff] at hj
      subst hj
      show Disjoint _ _
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      exact h1.1.2 h2.1.2
    · simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton]
      ext ⟨a, b⟩
      simp only [mem_sdiff, mem_prod, mem_union, mem_inter_iff]
      tauto

open scoped symmDiff in
lemma abs_sub_le_symmDiff [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A S T : Set Ω) :
    |(μ (A ∩ S)).toReal - (μ (A ∩ T)).toReal| ≤ (μ (S ∆ T)).toReal := by
  have key : ∀ S T : Set Ω, μ (A ∩ S) ≤ μ (A ∩ T) + μ (S ∆ T) := by
    intro S T
    calc μ (A ∩ S) ≤ μ ((A ∩ T) ∪ (S ∆ T)) := by
          apply measure_mono
          intro x hx
          by_cases hT : x ∈ T
          · exact Or.inl ⟨hx.1, hT⟩
          · exact Or.inr (Or.inl ⟨hx.2, hT⟩)
      _ ≤ μ (A ∩ T) + μ (S ∆ T) := measure_union_le _ _
  have k1 := ENNReal.toReal_mono (by finiteness) (key S T)
  have k2 := ENNReal.toReal_mono (by finiteness) (key T S)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at k1 k2
  rw [symmDiff_comm] at k2
  rw [abs_le]
  constructor <;> linarith

open scoped symmDiff in
/-- L3: by approximation, the integral bound holds for all sets of the product sigma algebra. -/
lemma all_bound (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (X Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (h : Ω → ℝ) (hhm : StronglyMeasurable[m] h) (hhi : Integrable h μ)
    (hU : ∀ G ∈ supClosure (rects m), ∀ A : Set Ω, MeasurableSet[m] A →
      |(μ (A ∩ gr X ⁻¹' G)).toReal - (μ (A ∩ gr Y ⁻¹' G)).toReal| ≤ ∫ ω in A, h ω ∂μ)
    (G : Set (Ω × β)) (hG : MeasurableSet[mp m] G) (A : Set Ω) (hA : MeasurableSet[m] A) :
    |(μ (A ∩ gr X ⁻¹' G)).toReal - (μ (A ∩ gr Y ⁻¹' G)).toReal| ≤ ∫ ω in A, h ω ∂μ := by
  have hgr : ∀ Z : Ω → β, Measurable Z → @Measurable Ω (Ω × β) mΩ (mp m) (gr Z) := by
    intro Z hZ
    exact @Measurable.prodMk Ω mΩ Ω β m _ _ _ (measurable_id'' hm) hZ
  let νX : @Measure (Ω × β) (mp m) := @Measure.map Ω (Ω × β) mΩ (mp m) (gr X) μ
  let νY : @Measure (Ω × β) (mp m) := @Measure.map Ω (Ω × β) mΩ (mp m) (gr Y) μ
  let ν : @Measure (Ω × β) (mp m) := νX + νY
  have : @IsFiniteMeasure (Ω × β) (mp m) ν := by
    have : @IsFiniteMeasure (Ω × β) (mp m) νX := by
      unfold νX; infer_instance
    have : @IsFiniteMeasure (Ω × β) (mp m) νY := by
      unfold νY; infer_instance
    unfold ν; infer_instance
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨G', hG', hν⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (Ω × β)
    (mp m) ν _ (rects m) (rects_isSetSemiring m)
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]
      exact ⟨univ, @MeasurableSet.univ Ω m, univ, MeasurableSet.univ, univ_prod_univ⟩,
      by simp⟩
    (@generateFrom_prod Ω β m _).symm G hG (ENNReal.ofReal ε) (by simpa using hε)
  have hb := hU G' hG' A hA
  have eX : μ ((gr X ⁻¹' G) ∆ (gr X ⁻¹' G')) ≤ νX (G' ∆ G) := by
    rw [symmDiff_comm, ← preimage_symmDiff]
    exact @Measure.le_map_apply Ω (Ω × β) mΩ (mp m) μ (gr X) ⟨gr X, hgr X hX, ae_eq_refl _⟩ _
  have eY : μ ((gr Y ⁻¹' G) ∆ (gr Y ⁻¹' G')) ≤ νY (G' ∆ G) := by
    rw [symmDiff_comm, ← preimage_symmDiff]
    exact @Measure.le_map_apply Ω (Ω × β) mΩ (mp m) μ (gr Y) ⟨gr Y, hgr Y hY, ae_eq_refl _⟩ _
  have hsum : (μ ((gr X ⁻¹' G) ∆ (gr X ⁻¹' G'))).toReal + (μ ((gr Y ⁻¹' G) ∆ (gr Y ⁻¹' G'))).toReal
      ≤ ε := by
    rw [← ENNReal.toReal_add (by finiteness) (by finiteness)]
    have : μ ((gr X ⁻¹' G) ∆ (gr X ⁻¹' G')) + μ ((gr Y ⁻¹' G) ∆ (gr Y ⁻¹' G')) ≤ ENNReal.ofReal ε :=
      (add_le_add eX eY).trans hν.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans (ENNReal.toReal_ofReal hε.le).le
  have dX := abs_sub_le_symmDiff μ A (gr X ⁻¹' G) (gr X ⁻¹' G')
  have dY := abs_sub_le_symmDiff μ A (gr Y ⁻¹' G) (gr Y ⁻¹' G')
  rw [abs_le] at hb dX dY ⊢
  constructor <;> linarith [hb.1, hb.2, dX.1, dX.2, dY.1, dY.2]


end OMA.P_mo_304640

open MeasureTheory Set OMA.P_mo_304640 in
theorem OMA.solution : type_of% @OMA.S_mo_304640.main := by
  intro Ω m mΩ μ _ hm d X Y hX hY
  refine ⟨{B | MeasurableSet B}, fun B hB => hB, ?_⟩
  intro Z hZ t h hh H
  set h' : Ω → ℝ := fun ω => max 0 (min (h ω) 1) with hh'def
  have hh'm : @Measurable Ω ℝ m _ h' := by
    have : @Measurable Ω ℝ m _ (fun ω => min (h ω) 1) := hh.min measurable_const
    exact measurable_const.max this
  have hh'sm : StronglyMeasurable[m] h' := hh'm.stronglyMeasurable
  have hh'i : Integrable h' μ := by
    refine (integrable_const (1 : ℝ)).mono' (hh'sm.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => ?_))
    simp only [hh'def, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith [le_max_left 0 (min (h ω) 1)]
    · exact max_le zero_le_one (min_le_right _ _)
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ h ω := by
    have e0 : (∅ : Set (Fin d → ℝ)) ∈ {B : Set (Fin d → ℝ) | MeasurableSet B} := by
      simp
    filter_upwards [H ∅ e0] with ω hω
    exact (abs_nonneg _).trans hω
  have H' : ∀ B : Set (Fin d → ℝ), MeasurableSet B → ∀ᵐ ω ∂μ,
      |OMA.S_mo_304640.condProb μ m (X ⁻¹' B) ω -
        OMA.S_mo_304640.condProb μ m (Y ⁻¹' B) ω| ≤ h' ω := by
    intro B hB
    have eB : B ∈ {B : Set (Fin d → ℝ) | MeasurableSet B} := by simpa using hB
    filter_upwards [H B eB, condProb_mem m μ hm (X ⁻¹' B) (hX hB),
      condProb_mem m μ hm (Y ⁻¹' B) (hY hB)] with ω hω h1 h2
    simp only [hh'def]
    refine le_max_of_le_right (le_min hω ?_)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hR := rect_bound m μ hm X Y hX hY h' hh'sm hh'i H'
  have hU := union_bound m μ hm X Y hX hY h' hh'sm hh'i hR
  have hA := all_bound m μ hm X Y hX hY h' hh'sm hh'i hU
  set G : Set (Ω × (Fin d → ℝ)) := {p | (∑ j : Fin d, p.2 j * Z p.1 j) ≤ t} with hGdef
  have hG : MeasurableSet[mp m] G := by
    let _i : MeasurableSpace (Ω × (Fin d → ℝ)) := mp m
    have hf : Measurable (fun p : Ω × (Fin d → ℝ) => ∑ j : Fin d, p.2 j * Z p.1 j) := by
      refine Finset.measurable_sum _ (fun j _ => ?_)
      refine ((measurable_pi_apply j).comp measurable_snd).mul ?_
      exact (measurable_pi_apply j).comp (hZ.comp measurable_fst)
    exact hf measurableSet_Iic
  have hZm : Measurable Z := hZ.mono hm le_rfl
  have hSX : MeasurableSet {w | (∑ j : Fin d, X w j * Z w j) ≤ t} := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hX).mul ((measurable_pi_apply j).comp hZm))
  have hSY : MeasurableSet {w | (∑ j : Fin d, Y w j * Z w j) ≤ t} := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ (fun j _ =>
      ((measurable_pi_apply j).comp hY).mul ((measurable_pi_apply j).comp hZm))
  have key := ae_bound m μ hm _ _ hSX hSY h' hh'sm hh'i (fun A hAm => hA G hG A hAm)
  filter_upwards [key, h0] with ω hω hω0
  refine hω.trans ?_
  simp only [hh'def]
  exact max_le hω0 (min_le_left _ _)
