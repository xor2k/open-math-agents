import OMAStatements.S_mo_300815
import Mathlib

namespace OMA.P_mo_300815

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point of `A` lying in the affine span of a convex extreme subset `F` lies in `F`. -/
lemma aff_mem {A F : Set E} (hF : IsExtreme ℝ A F) (hc : Convex ℝ F) {p : E} (hpA : p ∈ A)
    (hp : p ∈ affineSpan ℝ F) : p ∈ F := by
  have hp' : p ∈ affineSpan ℝ (Set.range (Subtype.val : F → E)) := by
    rwa [Subtype.range_coe]
  obtain ⟨s, a, ha1, hpa⟩ := eq_affineCombination_of_mem_affineSpan hp'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha1] at hpa
  set M : ℝ := ∑ i ∈ s, |a i| with hM
  have hM1 : 1 ≤ M := by
    rw [← ha1]; exact Finset.sum_le_sum (fun i _ => le_abs_self _)
  have hM0 : 0 < M := by linarith
  have hr : ∑ i ∈ s, (|a i| / M) • (i : E) ∈ F := by
    apply hc.sum_mem
    · intro i _; positivity
    · rw [← Finset.sum_div]; exact div_self hM0.ne'
    · intro i _; exact i.2
  rcases eq_or_lt_of_le hM1 with h1 | h1
  · have hnn : ∀ i ∈ s, 0 ≤ a i := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨j, hj, hj0⟩ := hcon
      have : ∑ i ∈ s, a i < ∑ i ∈ s, |a i| :=
        Finset.sum_lt_sum (fun i _ => le_abs_self _)
          ⟨j, hj, by rw [abs_of_neg hj0]; linarith⟩
      linarith
    rw [hpa]; exact hc.sum_mem hnn ha1 (fun i _ => i.2)
  · have hM1' : 0 < M - 1 := sub_pos.2 h1
    have hq : ∑ i ∈ s, ((|a i| - a i) / (M - 1)) • (i : E) ∈ F := by
      apply hc.sum_mem
      · intro i _; exact div_nonneg (sub_nonneg.2 (le_abs_self _)) hM1'.le
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, ha1]; exact div_self hM1'.ne'
      · intro i _; exact i.2
    refine hF.2 hpA (hF.1 hq) hr ⟨1 / M, (M - 1) / M, by positivity, div_pos hM1' hM0,
      by field_simp; ring, ?_⟩
    rw [hpa, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring

/-- Faces of a polytope are exposed. -/
lemma exposed (V : Finset E) {F : Set E} (hc : Convex ℝ F)
    (hF : IsExtreme ℝ (convexHull ℝ (V : Set E)) F) {w0 : E} (hw0 : w0 ∈ F) :
    ∃ v0 : E, (∀ f ∈ F, inner ℝ v0 f = inner ℝ v0 w0) ∧
      (∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v0 y ≤ inner ℝ v0 w0) ∧
      (∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v0 y = inner ℝ v0 w0 → y ∈ F) := by
  classical
  set A := convexHull ℝ (V : Set E) with hAdef
  have hA : Convex ℝ A := convex_convexHull ℝ _
  set Q : Set E := {u | u ∈ V ∧ u ∉ F} with hQ
  set P := convexHull ℝ Q with hP
  have hQfin : Q.Finite := V.finite_toSet.subset (fun u hu => hu.1)
  have hPsub : P ⊆ A \ F :=
    convexHull_min (fun u hu => ⟨subset_convexHull ℝ _ hu.1, hu.2⟩) (IsExtreme.convex_sdiff hA hF)
  have hdisj : Disjoint P (affineSpan ℝ F : Set E) := by
    rw [Set.disjoint_left]
    intro p hpP hpE
    exact (hPsub hpP).2 (aff_mem hF hc (hPsub hpP).1 hpE)
  obtain ⟨f, s, t, hfP, hst, hfE⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ Q) (hQfin.isCompact_convexHull (𝕜 := ℝ)) (affineSpan ℝ F).convex
    (affineSpan ℝ F).closed_of_finiteDimensional hdisj
  have hconst : ∀ e ∈ F, f e = f w0 := by
    intro e he
    by_contra hne
    have hd : f e - f w0 ≠ 0 := sub_ne_zero.2 hne
    have hmem : AffineMap.lineMap w0 e ((t - f w0 - 1) / (f e - f w0)) ∈ affineSpan ℝ F :=
      AffineMap.lineMap_mem _ (subset_affineSpan ℝ F hw0) (subset_affineSpan ℝ F he)
    have h := hfE _ hmem
    rw [AffineMap.lineMap_apply_module'] at h
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
    rw [div_mul_cancel₀ _ hd] at h
    linarith
  have key : ∀ y ∈ A, f y ≤ f w0 ∧ (f y = f w0 → y ∈ F) := by
    intro y hy
    rcases Set.eq_empty_or_nonempty Q with hQe | hQne
    · have hVF : (V : Set E) ⊆ F := by
        intro u hu
        by_contra hnu
        have h : u ∈ Q := ⟨hu, hnu⟩
        rw [hQe] at h; exact h
      have hyF : y ∈ F := convexHull_min hVF hc hy
      exact ⟨(hconst y hyF).le, fun _ => hyF⟩
    · have hsub : (V : Set E) ⊆ F ∪ Q := by
        intro u hu
        by_cases h : u ∈ F
        · exact Or.inl h
        · exact Or.inr ⟨hu, h⟩
      have hy2 : y ∈ convexJoin ℝ F P := by
        have h := convexHull_mono hsub hy
        rwa [convexHull_union ⟨w0, hw0⟩ hQne, hc.convexHull_eq] at h
      obtain ⟨a, ha, b, hb, α, β, hα, hβ, hαβ, rfl⟩ := mem_convexJoin.1 hy2
      have hfa := hconst a ha
      have hfb : f b < f w0 := by
        have h1 := hfP b hb
        have h2 := hfE w0 (subset_affineSpan ℝ F hw0)
        linarith
      have hval : f (α • a + β • b) = α * f w0 + β * f b := by
        simp [hfa]
      rw [hval]
      have hα' : α = 1 - β := by linarith
      subst hα'
      constructor
      · nlinarith
      · intro h
        have hb0 : β = 0 := by
          by_contra hne
          have : 0 < β := lt_of_le_of_ne hβ (Ne.symm hne)
          nlinarith
        subst hb0; simpa using ha
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_, ?_, ?_⟩
  · intro e he
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact hconst e he
  · intro y hy
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact (key y hy).1
  · intro y hy
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact (key y hy).2

lemma dir1 (V : Finset E) {F : Set E} (hc : Convex ℝ F)
    (hF : IsExtreme ℝ (convexHull ℝ (V : Set E)) F) {w0 : E} (hw0 : w0 ∈ F) {v : E}
    (hv : v ∈ intrinsicInterior ℝ
      {v : E | ∀ x ∈ F, ∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v y ≤ inner ℝ v x}) :
    F = {x | x ∈ convexHull ℝ (V : Set E) ∧
      ∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v y ≤ inner ℝ v x} := by
  set A := convexHull ℝ (V : Set E) with hAdef
  set N : Set E := {v : E | ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x} with hN
  have hvN : v ∈ N := intrinsicInterior_subset hv
  obtain ⟨v0, h1, h2, h3⟩ := exposed V hc hF hw0
  have hv0N : v0 ∈ N := fun x hx y hy => by rw [h1 x hx]; exact h2 y hy
  obtain ⟨z, hint, hzv⟩ := hv
  let g : ℝ → affineSpan ℝ N := fun t => ⟨AffineMap.lineMap v0 v (1 + t),
    AffineMap.lineMap_mem _ (subset_affineSpan ℝ N hv0N) (subset_affineSpan ℝ N hvN)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hg0 : g 0 = z := by
    apply Subtype.ext
    simp [g, hzv]
  have hopen : IsOpen (g ⁻¹' interior ((↑) ⁻¹' N : Set (affineSpan ℝ N))) :=
    isOpen_interior.preimage hg
  have h0 : (0 : ℝ) ∈ g ⁻¹' interior ((↑) ⁻¹' N : Set (affineSpan ℝ N)) := by
    rw [Set.mem_preimage, hg0]; exact hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : g (ε / 2) ∈ interior ((↑) ⁻¹' N : Set (affineSpan ℝ N)) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hN'' : g (ε / 2) ∈ ((↑) ⁻¹' N : Set (affineSpan ℝ N)) := interior_subset hmem
  have hN' : AffineMap.lineMap v0 v (1 + ε / 2) ∈ N := hN''
  apply Set.Subset.antisymm
  · intro x hx; exact ⟨hF.1 hx, fun y hy => hvN x hx y hy⟩
  · rintro x ⟨hxA, hxmax⟩
    apply h3 x hxA
    have e1 : inner ℝ v x = inner ℝ v w0 :=
      le_antisymm (hvN w0 hw0 x hxA) (hxmax w0 (hF.1 hw0))
    have e2 := hN' w0 hw0 x hxA
    rw [AffineMap.lineMap_apply_module'] at e2
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at e2
    rw [e1] at e2
    have e3 := h2 x hxA
    by_contra hne
    have hlt : inner ℝ v0 x < inner ℝ v0 w0 := lt_of_le_of_ne e3 hne
    nlinarith [mul_pos hε (sub_pos.2 hlt)]

lemma dir2 (V : Finset E) {F : Set E} {w0 : E} (hw0 : w0 ∈ F) {v : E}
    (hv : F = {x | x ∈ convexHull ℝ (V : Set E) ∧
      ∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v y ≤ inner ℝ v x}) :
    v ∈ intrinsicInterior ℝ
      {v : E | ∀ x ∈ F, ∀ y ∈ convexHull ℝ (V : Set E), inner ℝ v y ≤ inner ℝ v x} := by
  classical
  set A := convexHull ℝ (V : Set E) with hAdef
  set N : Set E := {v : E | ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x} with hN
  have hmemF : ∀ x, x ∈ F ↔ x ∈ A ∧ ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x := by
    intro x
    exact ⟨fun hx => by rw [hv] at hx; exact hx, fun hx => by rw [hv]; exact hx⟩
  have hFA : F ⊆ A := fun x hx => ((hmemF x).1 hx).1
  have hvmax : ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x := fun x hx => ((hmemF x).1 hx).2
  have hvN : v ∈ N := hvmax
  have hK : ∀ z ∈ affineSpan ℝ N, ∀ f ∈ F, inner ℝ z f = inner ℝ z w0 := by
    intro z hz
    refine affineSpan_induction (p := fun z => ∀ f ∈ F, inner ℝ z f = inner ℝ z w0) hz
      (fun z hz f hf => le_antisymm (hz w0 hw0 f (hFA hf)) (hz f hf w0 (hFA hw0))) ?_
    intro c a b d ha hb hd f hf
    simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left,
      ha f hf, hb f hf, hd f hf]
  have hstrict : ∀ u ∈ V, u ∉ F → inner ℝ v u < inner ℝ v w0 := by
    intro u hu hnu
    by_contra hcon
    push_neg at hcon
    apply hnu
    rw [hmemF]
    exact ⟨subset_convexHull ℝ _ hu, fun y hy => (hvmax w0 hw0 y hy).trans hcon⟩
  let U : Set E := {z | ∀ u ∈ V, u ∉ F → inner ℝ z u < inner ℝ z w0}
  have hU : IsOpen U := by
    have hUe : U = ⋂ u ∈ V, {z : E | u ∉ F → inner ℝ z u < inner ℝ z w0} := by
      ext z; simp [U]
    rw [hUe]
    apply isOpen_biInter_finset
    intro u _
    by_cases h : u ∈ F
    · simp [h]
    · simp only [h, not_false_eq_true, forall_const]
      exact isOpen_lt (by fun_prop) (by fun_prop)
  refine ⟨⟨v, subset_affineSpan ℝ N hvN⟩, ?_, rfl⟩
  have hsubset : ((↑) ⁻¹' U : Set (affineSpan ℝ N)) ⊆ (↑) ⁻¹' N := by
    rintro ⟨z, hz⟩ hzU x hx y hy
    show inner ℝ z y ≤ inner ℝ z x
    rw [hK z hz x hx]
    have hsub : A ⊆ {y | inner ℝ z y ≤ inner ℝ z w0} := by
      apply convexHull_min
      · intro u hu
        by_cases h : u ∈ F
        · exact (hK z hz u h).le
        · exact (hzU u hu h).le
      · exact convex_halfSpace_le (f := fun y => inner ℝ z y)
          ⟨fun a b => inner_add_right _ _ _, fun c a => by simp [real_inner_smul_right]⟩ _
    exact hsub hy
  exact interior_maximal hsubset (hU.preimage continuous_subtype_val) hstrict

end OMA.P_mo_300815

theorem OMA.solution : type_of% @OMA.S_mo_300815.main := by
  intro n V hV F hFne hFc hFe
  obtain ⟨w0, hw0⟩ := hFne
  apply Set.Subset.antisymm
  · intro v hv
    exact OMA.P_mo_300815.dir1 V hFc hFe hw0 hv
  · intro v hv
    exact OMA.P_mo_300815.dir2 V hw0 hv
