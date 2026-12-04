import OMAStatements.S_mo_286954

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_286954.Aux

lemma isLocalHom_of_scalars {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) (sY : k →+* A) (sX : k →+* B)
    (hcomp : φ.comp sY = sX) (hres : ∀ b : B, ∃ r : k, b - sX r ∈ nonunits B) :
    IsLocalHom φ := by
  constructor
  intro a ha
  by_contra hna
  obtain ⟨r, hr⟩ := hres (φ a)
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact hr ha
  have hunit : IsUnit (sY r) := (IsUnit.mk0 r hr0).map sY
  have hdiff : IsUnit (a - sY r) := by
    have hm : a ∈ IsLocalRing.maximalIdeal A := hna
    by_contra hd
    have h2 : a - sY r ∈ IsLocalRing.maximalIdeal A := hd
    have : sY r ∈ IsLocalRing.maximalIdeal A := by
      have := Ideal.sub_mem _ hm h2
      simpa using this
    exact this hunit
  have : φ (a - sY r) = φ a - sX r := by
    rw [map_sub, ← hcomp]; rfl
  apply hr
  rw [← this]
  exact hdiff.map φ

end OMA.S_mo_286954.Aux

open OMA.S_mo_286954 in
theorem OMA.solution : type_of% @OMA.S_mo_286954.main := by
  intro k _ _ X Y MX MY f overK x
  haveI := MX.locallyFiniteType
  set z := MX.inclusion.base x with hz
  have hzc : IsClosed ({z} : Set MX.ambient) := by
    have : z ∈ closedPoints MX.ambient := by rw [← MX.image]; exact ⟨x, rfl⟩
    exact this
  have hbij := (residueFieldIsoBase MX.base z hzc).inv
  set aX := Spec.preimage (MX.ambient.fromSpecStalk z ≫ MX.base) with haX
  have key : Spec.preimage (MX.ambient.fromSpecResidueField z ≫ MX.base) =
      aX ≫ MX.ambient.residue z := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, haX, Spec.map_preimage]
    simp [Scheme.fromSpecResidueField]
  have hsurj : Function.Surjective (aX ≫ MX.ambient.residue z) := by
    rw [← key]
    have : IsIso (residueFieldIsoBase MX.base z hzc).inv := inferInstance
    have h := (ConcreteCategory.isIso_iff_bijective _).mp this
    exact h.2
  haveI := MX.stalkIso x
  refine OMA.S_mo_286954.Aux.isLocalHom_of_scalars (f.hom.stalkMap x).hom
    (MY.scalars (f.hom.base x)).hom (MX.scalars x).hom ?_ ?_
  · rw [← overK x]; rfl
  · intro b
    set ψ := MX.inclusion.stalkMap x with hψ
    obtain ⟨r, hr⟩ := hsurj (MX.ambient.residue z ((inv ψ) b))
    refine ⟨r, ?_⟩
    have hr' : IsLocalRing.residue _ (aX r) = IsLocalRing.residue _ ((inv ψ) b) := hr
    have hm : (inv ψ) b - aX r ∈ IsLocalRing.maximalIdeal _ := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hr', sub_self]
    have hsX : (MX.scalars x).hom r = ψ (aX r) := rfl
    have hb : b = ψ ((inv ψ) b) := by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl
    intro hu
    apply hm
    have : IsUnit ((inv ψ) (ψ ((inv ψ) b - aX r))) := by
      apply IsUnit.map
      rw [map_sub, ← hb, ← hsX]; exact hu
    rwa [← CommRingCat.comp_apply, IsIso.hom_inv_id] at this
