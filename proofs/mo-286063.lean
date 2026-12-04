import OMAStatements.S_mo_286063
open OMA.S_mo_286063
open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_286063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap ℝ ℂ))).mpr
      (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite ℝ ℂ))
  · have hft : Algebra.FiniteType ℝ ℂ := by
      first | infer_instance | exact?
    have : Algebra.FinitePresentation ℝ ℂ := Algebra.FinitePresentation.of_finiteType.mp hft
    have : Algebra.FormallyUnramified ℝ ℂ := Algebra.FormallyUnramified.of_isSeparable ℝ ℂ
    have h : (algebraMap ℝ ℂ).Etale :=
      RingHom.etale_algebraMap.mpr Algebra.Etale.of_formallyUnramified_of_flat
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h
  · infer_instance
  · constructor
    intro f
    let g : ℂ →+* ℝ := (Quiver.Hom.unop (Scheme.Spec.preimage f)).hom
    have hg : g Complex.I * g Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [sq_nonneg (g Complex.I)]
