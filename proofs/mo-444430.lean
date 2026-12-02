import OMAStatements.S_mo_444430

open OMA.S_mo_444430 MeasureTheory Set TopologicalSpace
open scoped Matrix

universe u v

section

private theorem integrable_compactMeasure {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    (μ : CompactMeasure X) {f : X → E} (hf : Continuous f) : Integrable f μ.measure := by
  obtain ⟨K, hK, hμ⟩ := μ.carried
  have : IsFiniteMeasure μ.measure := ⟨μ.finite⟩
  have hKae : ∀ᵐ x ∂μ.measure, x ∈ K := ae_iff.2 hμ
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hKae] using
    hf.continuousOn.integrableOn_compact (μ := μ.measure) hK

/-- On a compact group, the constant sequence given by normalized Haar measure
already integrates to the projection onto invariant vectors. -/
private theorem strongPropertyT_compact (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] : StrongPropertyT.{u, v} G := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro ℓ
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := Measure.haarMeasure K
  have hmass : μ univ = 1 := Measure.haarMeasure_self (K₀ := K)
  have : IsProbabilityMeasure μ := ⟨hmass⟩
  let pos : CompactMeasure G := ⟨μ, by simp [hmass], ⟨univ, isCompact_univ, by simp⟩⟩
  let neg : CompactMeasure G := ⟨0, by simp, ⟨∅, isCompact_empty, by simp⟩⟩
  refine ⟨1, zero_lt_one, fun c _ ↦ ⟨fun _ ↦ (pos, neg), ?_⟩⟩
  intro E _ _ _ π hπ hgrowth
  have hi (x : E) : Integrable (fun g ↦ π g x) μ := integrable_compactMeasure pos (hπ x)
  let A : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ ∫ g, π g x ∂μ
      map_add' := fun x y ↦ by
        simpa only [map_add] using integral_add (hi x) (hi y)
      map_smul' := fun a x ↦ by
        simpa only [map_smul, RingHom.id_apply] using integral_smul a (fun g ↦ π g x) }
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image ℓ.continuous_toFun.continuousOn
  have hnorm (x : E) : ‖A x‖ ≤ Real.exp (c + L) * ‖x‖ := by
    have hb (g : G) : ‖π g x‖ ≤ Real.exp (c + L) * ‖x‖ := calc
      _ ≤ ‖π g‖ * ‖x‖ := (π g).le_opNorm x
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
        refine (hgrowth g).trans (Real.exp_le_exp.mpr ?_)
        simpa only [one_mul] using add_le_add_right (hL (mem_image_of_mem ℓ.toFun (mem_univ g))) c
    simpa [A, measureReal_def, hmass] using
      (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb))
  let P := A.mkContinuous _ hnorm
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x g
    change π g (∫ h, π h x ∂μ) = ∫ h, π h x ∂μ
    rw [← (π g).integral_comp_comm (hi x)]
    simpa only [map_mul, mul_apply_eq_comp] using
      integral_mul_left_eq_self (μ := μ) (fun h ↦ π h x) g
  · intro x hx
    change (∫ g, π g x ∂μ) = x
    simp [hx, measureReal_def, hmass]
  · intro n x
    change ‖(∫ g, π g x ∂μ) - (∫ g, π g x ∂(0 : Measure G)) -
      (∫ g, π g x ∂μ)‖ ≤ _
    simp only [integral_zero_measure, sub_zero, sub_self, norm_zero]
    positivity

private noncomputable def pushCompactMeasure {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {q : X → Y} (hq : Continuous q) (μ : CompactMeasure X) : CompactMeasure Y where
  measure := Measure.map q μ.measure
  finite := by simpa [Measure.map_apply hq.measurable MeasurableSet.univ] using μ.finite
  carried := by
    obtain ⟨K, hK, hμ⟩ := μ.carried
    refine ⟨q '' K, hK.image hq, ?_⟩
    rw [Measure.map_apply hq.measurable (hK.image hq).isClosed.measurableSet.compl]
    refine measure_mono_null (fun x hx hxK ↦ hx (mem_image_of_mem q hxK)) hμ

/-- Pull back lengths and representations, and push the common measures forward. -/
private theorem strongPropertyT_of_surjective {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] (q : G →* H) (hq : Continuous q)
    (hsurj : Function.Surjective q) (hG : StrongPropertyT.{u, v} G) :
    StrongPropertyT.{u, v} H := by
  let : MeasurableSpace G := borel G
  let : MeasurableSpace H := borel H
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace H := ⟨rfl⟩
  intro ℓ
  let L : Length G :=
    { toFun := ℓ.toFun ∘ q
      continuous_toFun := ℓ.continuous_toFun.comp hq
      nonneg := fun g ↦ ℓ.nonneg (q g)
      map_one := by simpa only [Function.comp_apply, map_one] using ℓ.map_one
      map_inv := fun g ↦ by simpa only [Function.comp_apply, map_inv] using ℓ.map_inv (q g)
      map_mul_le := fun g h ↦ by
        simpa only [Function.comp_apply, map_mul] using ℓ.map_mul_le (q g) (q h) }
  obtain ⟨s, hs, havg⟩ := hG L
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨μ, hμ⟩ := havg c hc
  refine ⟨fun n ↦ (pushCompactMeasure hq (μ n).1, pushCompactMeasure hq (μ n).2), ?_⟩
  intro E _ _ _ π hπ hgrowth
  obtain ⟨P, hP, hfix, happ⟩ :=
    hμ E (π.comp q) (fun x ↦ (hπ x).comp hq) (fun g ↦ hgrowth (q g))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x h
    obtain ⟨g, rfl⟩ := hsurj h
    exact hP x g
  · exact fun x hx ↦ hfix x fun g ↦ hx (q g)
  · intro n x
    have hm (ν : CompactMeasure G) :
        (∫ h, π h x ∂(pushCompactMeasure hq ν).measure) =
          ∫ g, (π.comp q) g x ∂ν.measure :=
      integral_map (hq.measurable.aemeasurable)
        (integrable_compactMeasure (pushCompactMeasure hq ν) (hπ x)).aestronglyMeasurable
    simpa only [integrateAction, hm] using happ n x

private theorem specialOrthogonal_isTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  continuous_mul := continuous_mul
  continuous_inv := continuous_induced_rng.2 (by
    exact continuous_subtype_val.matrix_transpose)

/-- The orthogonality and determinant equations cut out a closed subset of
the compact cube of matrices with entries in `[-1, 1]`. -/
private theorem specialOrthogonal_compact (n : ℕ) :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  let S := (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  have hclosed : IsClosed S := by
    have hS : S = {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
      ext A
      exact Matrix.mem_specialOrthogonalGroup_iff.trans
        (and_congr (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ) Iff.rfl)
    rw [hS]
    exact (isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hc : IsCompact ((Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    isCompact_Icc.matrix
  refine isCompact_iff_compactSpace.mp (hc.of_isClosed_subset hclosed ?_)
  intro A hA i j
  have hAA := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
  have hrow : ∑ k : Fin n, A i k * A i k = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i i) hAA
  have hsq : A i j ^ 2 ≤ 1 := by
    rw [pow_two, ← hrow]
    exact Finset.single_le_sum (f := fun k ↦ A i k * A i k)
      (fun k _ ↦ mul_self_nonneg (A i k)) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq' (by simpa only [one_pow] using hsq) zero_le_one

end

theorem OMA.solution : type_of% @OMA.S_mo_444430.main := by
  refine ⟨?_, strongPropertyT_compact, ?_⟩
  · intro n _
    have := specialOrthogonal_isTopologicalGroup n
    have := specialOrthogonal_compact n
    exact strongPropertyT_compact (Matrix.specialOrthogonalGroup (Fin n) ℝ)
  · intro G _ _ _ _ _ N _ hN hG
    have : IsClosed (N : Set G) := hN
    exact strongPropertyT_of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective N) hG
