import OMAStatements.S_mo_87864

noncomputable section
namespace OMA.S_mo_87864_Proof
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_87864
open scoped NNReal ENNReal

lemma survive_add_jump (t : ℝ≥0) : survive t + jump t = 1 := by
  rw [survive, jump, ← ENNReal.ofReal_add (Real.exp_nonneg _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)))]
  simp

lemma survive_mul (s t : ℝ≥0) : survive s * survive t = survive (s + t) := by
  rw [survive, survive, survive, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2; push_cast; ring

lemma survive_jump (s t : ℝ≥0) : survive s * jump t + jump s = jump (s + t) := by
  rw [survive, jump, jump, jump, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.coe_nonneg)))]
  congr 1; push_cast; rw [neg_add, Real.exp_add]; ring

variable {X : Type} [MeasurableSpace X]

lemma law_apply (A : X → ℝ → X) (p : X) (hA : action A p) (t : ℝ≥0) (x : X) {S : Set X}
    (hS : MeasurableSet S) :
    law A p t x S = survive t * gaussianReal 0 t ((fun u => A x u) ⁻¹' S)
      + jump t * (Measure.dirac p S) := by
  have hAx : Measurable (A x) := hA.1.comp measurable_prodMk_left
  simp only [law, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply hAx hS]

lemma law_meas (A : X → ℝ → X) (p : X) (hA : action A p) (t : ℝ≥0) :
    Measurable (law A p t) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  simp_rw [law_apply A p hA t _ hS]
  refine (Measurable.const_mul ?_ _).add measurable_const
  exact measurable_measure_prodMk_left (hA.1 hS)

lemma law_p (A : X → ℝ → X) (p : X) (hA : action A p) (t : ℝ≥0) :
    law A p t p = Measure.dirac p := by
  ext S hS
  rw [law_apply A p hA t p hS]
  by_cases h : p ∈ S
  · have : (fun u => A p u) ⁻¹' S = univ := by ext u; simp [hA.2.2.2 u, h]
    rw [this]; simp [h, survive_add_jump]
  · have : (fun u => A p u) ⁻¹' S = ∅ := by ext u; simp [hA.2.2.2 u, h]
    rw [this]; simp [h, Measure.dirac_apply' p hS]

lemma ck (A : X → ℝ → X) (p : X) (hA : action A p) (s t : ℝ≥0) (x : X) :
    (law A p s x).bind (law A p t) = law A p (s+t) x := by
  have hm := law_meas A p hA t
  have hAx : Measurable (A x) := hA.1.comp measurable_prodMk_left
  ext S hS
  rw [Measure.bind_apply hS hm.aemeasurable]
  have hk : Measurable fun y => law A p t y S := (Measure.measurable_coe hS).comp hm
  have hdef : law A p s x = survive s • (gaussianReal 0 s).map (A x) + jump s • Measure.dirac p := rfl
  rw [hdef, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hk hAx, lintegral_dirac' _ hk, law_p A p hA]
  simp_rw [law_apply A p hA t _ hS, law_apply A p hA (s+t) x hS, hA.2.2.1]
  have hmi : Measurable fun u => gaussianReal 0 t ((fun v => A x (u + v)) ⁻¹' S) :=
    measurable_measure_prodMk_left (s := {z : ℝ × ℝ | A x (z.1 + z.2) ∈ S})
      ((hAx.comp measurable_add) hS)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmi, lintegral_const,
    measure_univ]
  have key : ∫⁻ u, gaussianReal 0 t ((fun v => A x (u + v)) ⁻¹' S) ∂(gaussianReal 0 s)
      = gaussianReal 0 (s+t) ((fun u => A x u) ⁻¹' S) := by
    have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := s) (v₂ := t)
    rw [add_zero] at this
    rw [← this, Measure.conv, Measure.map_apply measurable_add (hAx hS),
      Measure.prod_apply (measurable_add (hAx hS))]
    rfl
  rw [key, ← survive_mul, ← survive_jump]
  ring

lemma part2a [TopologicalSpace X] (p : X) (A : X → ℝ → X) (hA : action A p)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∀ t, ν (Ioi t) = survive t ∧ ν (Iic t) = jump t) (x : X) (t : ℝ≥0) :
    HasLaw (path A p x B t) (law A p t x) (P.prod ν) := by
  have hAx : Measurable (A x) := hA.1.comp measurable_prodMk_left
  have hmeas : Measurable (path A p x B t) := by
    unfold path
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hAx.comp (hBm t)).comp measurable_fst) measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, law_apply A p hA t x hS]
  have hG : P (B t ⁻¹' (A x ⁻¹' S)) = gaussianReal 0 t (A x ⁻¹' S) := by
    rw [← (hB.1.hasLaw_eval t).map_eq, Measure.map_apply (hBm t) (hAx hS)]
  by_cases hp : p ∈ S
  · have : path A p x B t ⁻¹' S = (B t ⁻¹' (A x ⁻¹' S)) ×ˢ Ioi t ∪ univ ×ˢ Iic t := by
      ext ⟨w, τ⟩
      rcases lt_or_ge t τ with h | h
      · simp [path, h, not_le.mpr h]
      · simp [path, h, not_lt.mpr h, hp]
    rw [this, measure_union (Set.disjoint_prod.mpr (Or.inr (Set.Iic_disjoint_Ioi le_rfl).symm))
      (MeasurableSet.univ.prod measurableSet_Iic), Measure.prod_prod, Measure.prod_prod,
      measure_univ, hG, (hν t).1, (hν t).2, Measure.dirac_apply_of_mem hp]
    ring
  · have : path A p x B t ⁻¹' S = (B t ⁻¹' (A x ⁻¹' S)) ×ˢ Ioi t := by
      ext ⟨w, τ⟩
      rcases lt_or_ge t τ with h | h
      · simp [path, h]
      · simp [path, h, not_lt.mpr h, hp]
    rw [this, Measure.prod_prod, hG, (hν t).1, Measure.dirac_apply' p hS]
    simp [hp, mul_comm]

lemma part3 (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]
    (p : X) (f : ℝ → X) (hf : Continuous f) (hi : Function.Injective f) (hp : p ∉ range f) :
    ∃ A, action A p ∧ (∀ x, Continuous (A x)) ∧ (∀ u v, A (f u) v = f (u+v)) := by
  classical
  have he : MeasurableEmbedding f := hf.measurableEmbedding hi
  let G : X → ℝ := Function.extend f id (fun _ => 0)
  have hGm : Measurable G := he.measurable_extend measurable_id measurable_const
  have hGf : ∀ u, G (f u) = u := fun u => hi.extend_apply _ _ u
  refine ⟨fun x v => if x ∈ range f then f (G x + v) else x, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change Measurable (fun z : X × ℝ => if z.1 ∈ range f then f (G z.1 + z.2) else z.1)
    exact Measurable.ite (he.measurableSet_range.preimage measurable_fst)
      (he.measurable.comp ((hGm.comp measurable_fst).add measurable_snd)) measurable_fst
  · intro x
    by_cases h : x ∈ range f
    · obtain ⟨u, rfl⟩ := h; simp [hGf]
    · simp [h]
  · intro x u v
    by_cases h : x ∈ range f
    · simp [h, hGf, add_assoc]
    · simp [h]
  · intro u; simp [hp]
  · intro x
    by_cases h : x ∈ range f
    · simp only [h, if_true]; fun_prop
    · simp only [h, if_false]; exact continuous_const
  · intro u v; simp [hGf]

end OMA.S_mo_87864_Proof

open OMA.S_mo_87864_Proof MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_87864 in
theorem OMA.solution : type_of% @OMA.S_mo_87864.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ p
    refine ⟨⟨measurable_fst, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩, ?_⟩
    intro A hA
    refine ⟨law_meas A p hA, ?_, ?_, ck A p hA⟩
    · intro t x
      constructor
      rw [law_apply A p hA t x MeasurableSet.univ]
      simp [survive_add_jump]
    · intro x
      have hAx : Measurable (A x) := hA.1.comp measurable_prodMk_left
      simp [law, survive, jump, Measure.map_dirac' hAx, hA.2.1]
  · intro X _ _ p A hA hc Ω _ P _ B hB hBm ν _ hν x
    refine ⟨part2a p A hA P B hB hBm ν hν x, ?_⟩
    filter_upwards [hB.2] with w hw τ
    have hcont : Continuous fun t => A x (B t w) := (hc x).comp hw
    refine ⟨?_, ?_, ?_⟩
    · refine hcont.continuousOn.congr (fun t ht => ?_)
      simp [path, show t < τ from ht]
    · refine ((hcont.tendsto τ).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [path, show t < τ from ht]
    · intro t ht
      simp [path, not_lt.mpr ht]
  · intro X _ _ _ _ p f hf hi hp
    exact part3 X p f hf hi hp
  · intro X _ _ f hf u v
    exact (isPreconnected_range hf).subsingleton (mem_range_self u) (mem_range_self v)
