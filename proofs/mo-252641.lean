import OMAStatements.S_mo_252641

open Module MeasureTheory CompactlySupportedContinuousMap OMA.S_mo_252641
open scoped CompactlySupported

namespace CoefficientProof

lemma tested_iff {E Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    (P : E →ₗ[ℝ] Dual ℝ Z) (L : Dual ℝ E) :
    Tested P L ↔ ∃ z, ∀ e, L e = P e z := by
  constructor
  · intro h
    let F : WeakBilin P →L[ℝ] ℝ := { toLinearMap := L, cont := h }
    obtain ⟨z, hz⟩ := LinearMap.dualEmbedding_surjective P F
    exact ⟨z, fun e => (DFunLike.congr_fun hz e).symm⟩
  · rintro ⟨z, hz⟩
    have he : ⇑L = fun e => P e z := funext hz
    unfold Tested
    rw [he]
    exact WeakBilin.eval_continuous P z

end CoefficientProof

open CoefficientProof

theorem OMA.solution : type_of% @OMA.S_mo_252641.main := by
  intro U V W _ _ _ _ _ _ b d hd
  refine ⟨?_, ?_, tested_iff (E := ↥(ClosedForms b)) (Z := ↥(LinearMap.ker d)) (pairing b d), ?_, ?_⟩
  · intro ℓ
    constructor
    · intro h
      obtain ⟨a, ha⟩ := LinearMap.exists_extend ℓ
      have hc : a ∈ ClosedForms b := by
        apply (Submodule.mem_dualAnnihilator _).mpr
        rintro _ ⟨u, rfl⟩
        have hu : b u ∈ LinearMap.ker d := LinearMap.congr_fun hd u
        exact (LinearMap.congr_fun ha ⟨b u, hu⟩).trans (h _ ⟨u, rfl⟩)
      exact ⟨⟨a, hc⟩, ha⟩
    · rintro ⟨a, rfl⟩ z hz
      exact (Submodule.mem_dualAnnihilator _).mp a.property z.val hz
  · intro a a'
    constructor
    · intro h
      obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
      obtain ⟨η, hη⟩ := LinearMap.exists_extend ((a.val - a'.val).comp s)
      refine ⟨η, ?_⟩
      ext v
      let w := d.rangeRestrict v
      have hv : v - s w ∈ LinearMap.ker d := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact (congrArg Subtype.val (LinearMap.congr_fun hs w)).symm
      have he : (a.val - a'.val) (v - s w) = 0 :=
        sub_eq_zero.mpr (LinearMap.congr_fun h ⟨_, hv⟩)
      rw [map_sub, sub_eq_zero] at he
      exact he.trans (LinearMap.congr_fun hη w).symm
    · rintro ⟨η, hη⟩
      ext z
      change a.val z.val = a'.val z.val
      rw [← sub_eq_zero, ← LinearMap.sub_apply, hη, LinearMap.comp_apply,
        LinearMap.mem_ker.mp z.property, map_zero]
  · intro z z'
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    simp only [map_sub, sub_eq_zero]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.val a.property⟩
  · intro X _ _ _ _ _ T
    refine ⟨?_, ?_, ?_⟩
    · intro z
      constructor
      · intro h
        let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
          PositiveLinearMap.mk₀ (((pairing b d).comp T).flip z) h
        refine ⟨RealRMK.rieszMeasure Λ, ⟨inferInstance, RealRMK.integral_rieszMeasure Λ⟩, ?_⟩
        rintro μ ⟨hμ, he⟩
        exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
          (he f).trans (RealRMK.integral_rieszMeasure Λ f).symm
      · rintro ⟨μ, ⟨_, he⟩, _⟩ f hf
        rw [← he f]
        exact integral_nonneg (fun x => hf x)
    · intro μ _
      exact tested_iff (E := C_c(X, ℝ)) (Z := ↥(LinearMap.ker d)) ((pairing b d).comp T) (integralPositiveLinearMap μ).toLinearMap
    · intro μ z z' g h
      simp only [← h, CompactlySupportedContinuousMap.mul_apply]
