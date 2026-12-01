import OMAStatements.S_mo_292634

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_292634.main := by
  let φ := CommRingCat.ofHom (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
  have hIntegral : IsIntegralHom (Spec.map φ) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  refine ⟨_, _, Spec.map φ, inferInstance, inferInstance, ValuativeCriterion.iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hClosed : UniversallyClosed (Spec.map φ) := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hClosed
    exact hClosed.1
  · exact IsSeparated.valuativeCriterion _
  · intro hFiniteType
    have hφ : φ.hom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hFiniteType
    have : Algebra.FiniteType (ZMod 2) (AlgebraicClosure (ZMod 2)) :=
      RingHom.finiteType_algebraMap.mp hφ
    have : Module.Finite (ZMod 2) (AlgebraicClosure (ZMod 2)) := Algebra.IsIntegral.finite
    have : Finite (AlgebraicClosure (ZMod 2)) := Module.finite_of_finite (ZMod 2)
    exact not_finite (AlgebraicClosure (ZMod 2))
