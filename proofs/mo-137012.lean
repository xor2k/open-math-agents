import OMAStatements.S_mo_137012
import Mathlib

open OMA.S_mo_137012

theorem OMA.solution : type_of% @OMA.S_mo_137012.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ L _ _ β ⟨halt, hjac⟩
    have hanti : IsAntisymm β := by
      intro x y
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hderiv : ∀ x : L, IsBracketDeriv β (β x) := by
      intro x y z
      have h := hjac x y z
      have h1 : β y (β z x) = -β y (β x z) := by rw [hanti z x, map_neg]
      have h2 : β z (β x y) = -β (β x y) z := hanti z (β x y)
      rw [h1, h2] at h
      exact eq_of_sub_eq_zero (by
        rw [show β x (β y z) - (β (β x y) z + β y (β x z)) =
          β x (β y z) + -β y (β x z) + -β (β x y) z by abel, h])
    refine ⟨hanti, ?_, hderiv, ?_⟩
    · intro x y
      rw [hanti (β x y) x, hanti y x, map_neg]
    · intro x y
      ext z
      change β (β x y) z = β x (β y z) - β y (β x z)
      have h := hjac x y z
      have h1 : β z (β x y) = -β (β x y) z := hanti z (β x y)
      have h2 : β y (β z x) = -β y (β x z) := by rw [hanti z x, map_neg]
      rw [h1, h2] at h
      exact eq_of_sub_eq_zero (by
        rw [show β (β x y) z - (β x (β y z) - β y (β x z)) =
          -(β x (β y z) + -β y (β x z) + -β (β x y) z) by abel, h, neg_zero])
  · intro k _ V W _ _ _ _ u₁ u₂ v₁ v₂ f
    ext x; rfl
  · intro k _ σ
    refine ⟨fun i => MvPolynomial.aeval_X _ i, fun i => MvPolynomial.aeval_X _ i, ?_, ?_, ?_, ?_⟩
    · apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, polyComul, polyTwist, MvPolynomial.aeval_X, map_add, add_comm]
    · apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, polyComul, polyCounitL, MvPolynomial.aeval_X, map_add, add_zero]
    · apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, polyComul, polyCounitR, MvPolynomial.aeval_X, map_add, zero_add]
    · apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, polyComul, polyCoassocL, polyCoassocR, MvPolynomial.aeval_X, map_add, add_assoc]
  · intro k _ L _ _ β _ d₁ d₂ h₁ h₂ x y
    change d₁ (d₂ (β x y)) - d₂ (d₁ (β x y)) =
      β (d₁ (d₂ x) - d₂ (d₁ x)) y + β x (d₁ (d₂ y) - d₂ (d₁ y))
    rw [h₂ x y, h₁ x y, map_add, map_add, h₁ (d₂ x) y, h₁ x (d₂ y), h₂ (d₁ x) y, h₂ x (d₁ y)]
    simp only [map_sub, LinearMap.sub_apply]
    abel
