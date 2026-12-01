import OMAStatements.S_mo_432755

/-!
The counterexample uses the fibre concentration argument of Halmos, *Measure Theory*,
§48, exercise 4. We normalize Haar outer measure on the trace σ-algebra of a set of
coset representatives for a countable subgroup of the circle. The inclusion admits
conditional Dirac distributions. A reverse conditional measure would force a measurable
subset of the range to have full marginal measure, even though each such subset is null.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace OMA.S_mo_432755

private lemma exists_dirac_rcpd {Ω X : Type*} [m : MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) {f : Ω → X} (hf : Measurable f) :
    ∃ D, IsRCPD m P f D := by
  classical
  refine ⟨fun B w => B.indicator 1 (f w), ?_, ?_, ?_, ?_⟩
  · intro B _ w
    by_cases hw : f w ∈ B <;> simp [hw]
  · exact Eventually.of_forall fun w =>
      ⟨Measure.dirac (f w), inferInstance, fun B hB => Measure.dirac_apply' (f w) hB⟩
  · intro B hB
    exact (measurable_const.indicator hB).comp hf
  · intro A B _ hB
    change P (A ∩ f ⁻¹' B) = ∫⁻ w in A, (f ⁻¹' B).indicator 1 w ∂P
    rw [lintegral_indicator_one (hf hB), Measure.restrict_apply (hf hB), inter_comm]

/-- Conditioning the full σ-algebra over a countably separated target forces the
conditional probabilities to be concentrated on the fibres almost everywhere. -/
private lemma ae_mem_range_of_rcpm {Ω X : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {P : Measure Ω} {f : Ω → X} (hf : Measurable f) {M : Set Ω → X → ℝ≥0∞}
    (hM : IsRCPM m P f M) : ∀ᵐ x ∂(P.map f), x ∈ range f := by
  have hzero (B : Set X) (hB : MeasurableSet B) :
      ∀ᵐ x ∂(P.map f), x ∉ B → M (f ⁻¹' B) x = 0 := by
    have h := hM.2.2.2 _ _ (hf hB) hB.compl
    rw [← preimage_inter, inter_compl_self, preimage_empty, measure_empty] at h
    exact (setLIntegral_eq_zero_iff hB.compl (hM.2.2.1 _ (hf hB))).1 h.symm
  obtain ⟨C, hC, hsep⟩ := exists_seq_separating X (p := MeasurableSet) MeasurableSet.univ univ
  filter_upwards [hM.2.1, ae_all_iff.2 (fun n => (hzero _ (hC n)).and (hzero _ (hC n).compl))]
    with x hx hxzero
  obtain ⟨ν, hν, hνM⟩ := hx
  let _ : IsProbabilityMeasure ν := hν
  have hagree (n : ℕ) : ∀ᵐ w ∂ν, f w ∈ C n ↔ x ∈ C n := by
    by_cases hxC : x ∈ C n
    · have hnull := (hνM _ (hf (hC n).compl)).trans ((hxzero n).2 (by simpa using hxC))
      exact ae_iff.2 (by simpa only [hxC, iff_true, preimage, mem_compl_iff] using hnull)
    · have hnull := (hνM _ (hf (hC n))).trans ((hxzero n).1 hxC)
      exact ae_iff.2 (by simpa only [hxC, iff_false, not_not, preimage] using hnull)
  obtain ⟨w, hw⟩ := (ae_all_iff.2 hagree).exists
  exact ⟨w, hsep _ (mem_univ _) _ (mem_univ _) hw⟩

/-- The outer measure of images defines a measure on the trace σ-algebra of any subset. -/
private noncomputable def traceMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) : Measure S :=
  (OuterMeasure.comap Subtype.val μ.toOuterMeasure).toMeasure (by
    intro T hT U
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hT
    simp only [OuterMeasure.comap_apply, Measure.coe_toOuterMeasure,
      image_inter_preimage, image_sdiff_preimage]
    exact (measure_inter_add_sdiff (Subtype.val '' U) hB).symm)

private lemma traceMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} {T : Set S} (hT : MeasurableSet T) :
    traceMeasure μ S T = μ (Subtype.val '' T) :=
  toMeasure_apply (OuterMeasure.comap Subtype.val μ.toOuterMeasure) _ hT

private lemma exists_circle_subset :
    ∃ S : Set UnitAddCircle, (volume : Measure UnitAddCircle) S ≠ 0 ∧
      ∀ T : Set UnitAddCircle, MeasurableSet T → T ⊆ S → volume T = 0 := by
  let a : UnitAddCircle := (Real.sqrt 2 : ℝ)
  have ha : addOrderOf a = 0 := AddCircle.denseRange_zsmul_iff.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two))
  have hinj : Injective (fun n : ℤ => n • a) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp ha)
  let H := AddSubgroup.zmultiples a
  let q := QuotientAddGroup.mk' H
  let r : UnitAddCircle ⧸ H → UnitAddCircle := Quotient.out
  have hr (y : UnitAddCircle ⧸ H) : q (r y) = y := QuotientAddGroup.out_eq' y
  have hz (n : ℤ) : q (n • a) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := H) _).2 (AddSubgroup.zsmul_mem_zmultiples a n)
  let S := range r
  let shift (T : Set UnitAddCircle) (n : ℤ) := (fun x => n • a + x) ⁻¹' T
  have hshift (T : Set UnitAddCircle) (n : ℤ) : volume (shift T n) = volume T :=
    measure_preimage_add volume (n • a) T
  refine ⟨S, ?_, ?_⟩
  · intro hS
    have hcover : (⋃ n, shift S n) = univ := eq_univ_of_forall fun x => by
      have hdiff : r (q x) - x ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).1
        change q (r (q x) - x) = 0
        rw [map_sub, hr, sub_self]
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hdiff
      refine mem_iUnion.2 ⟨n, q x, ?_⟩
      change r (q x) = n • a + x
      rw [hn, sub_add_cancel]
    have hnull : volume (⋃ n, shift S n) = 0 :=
      measure_iUnion_null fun n => (hshift S n).trans hS
    rw [hcover, UnitAddCircle.measure_univ] at hnull
    exact one_ne_zero hnull
  · intro T hT hTS
    have hdis : Pairwise (Disjoint on shift T) := by
      intro i j hij
      refine Set.disjoint_left.2 fun x hxi hxj => hij (hinj ?_)
      obtain ⟨b, hb⟩ := hTS hxi
      obtain ⟨c, hc⟩ := hTS hxj
      change r b = i • a + x at hb
      change r c = j • a + x at hc
      have hbq : b = q x := by rw [← hr b, hb, map_add, hz, zero_add]
      have hcq : c = q x := by rw [← hr c, hc, map_add, hz, zero_add]
      exact add_right_cancel (hb.symm.trans ((congrArg r (hbq.trans hcq.symm)).trans hc))
    by_contra h
    apply measure_ne_top volume (⋃ n, shift T n)
    rw [measure_iUnion hdis (fun n => measurable_id.const_add _ hT)]
    simp_rw [hshift]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h

private lemma counterexample.{u, v} : ¬ (type_of% @OMA.S_mo_432755.main.{u, v}) := by
  intro h
  obtain ⟨S, hS, hzero⟩ := exists_circle_subset
  let μ : Measure UnitAddCircle := volume
  let P₀ : Measure S := (μ S)⁻¹ • traceMeasure μ S
  have : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, Measure.smul_apply, traceMeasure_apply μ MeasurableSet.univ,
      Subtype.coe_image_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hS (measure_ne_top μ S)⟩
  let P : Measure (ULift.{u} S) := P₀.map ULift.up
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map measurable_up.aemeasurable
  let f : ULift.{u} S → ULift.{v} UnitAddCircle := fun w => ULift.up w.down.val
  have hf : Measurable f := measurable_up.comp (measurable_subtype_coe.comp measurable_down)
  obtain ⟨M, hM⟩ := h (ULift.{u} S) (ULift.{v} UnitAddCircle) inferInstance P le_rfl f hf
    (exists_dirac_rcpd P hf)
  have hrange : range f = ULift.down ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact w.down.property
    · intro hx
      exact ⟨ULift.up ⟨x.down, hx⟩, by cases x; rfl⟩
  have hrangeNull : (P.map f) (range f)ᶜ = 0 := ae_iff.1 (ae_mem_range_of_rcpm hf hM)
  obtain ⟨N, hNsub, hNm, hNnull⟩ := exists_measurable_superset_of_null hrangeNull
  let T : Set UnitAddCircle := ULift.up ⁻¹' Nᶜ
  have hTm : MeasurableSet T := measurable_up hNm.compl
  have hsub : T ⊆ S := by
    intro x hx
    by_contra hxs
    apply hx (hNsub ?_)
    simpa only [hrange, mem_compl_iff, mem_preimage, ULift.down_up] using hxs
  have hmapNull : (P.map f) Nᶜ = 0 := by
    rw [Measure.map_apply hf hNm.compl]
    change (P₀.map ULift.up) (f ⁻¹' Nᶜ) = 0
    rw [Measure.map_apply measurable_up (hf hNm.compl)]
    change ((μ S)⁻¹ • traceMeasure μ S) (Subtype.val ⁻¹' T) = 0
    rw [Measure.smul_apply, traceMeasure_apply μ (measurable_subtype_coe hTm),
      image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.mpr hsub,
      hzero T hTm hsub, smul_zero]
  have : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hmapOne := (prob_compl_eq_zero_iff hNm.compl).1 (by simpa only [compl_compl] using hNnull)
  exact zero_ne_one (hmapNull.symm.trans hmapOne)

end OMA.S_mo_432755

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432755.main) :=
  OMA.S_mo_432755.counterexample
