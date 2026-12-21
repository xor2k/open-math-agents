import OMAStatements.S_mo_212092
import Mathlib

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  intro Y T M p q _ _ _ _ R F _ _ _ _ _ _ I U A N _ _ _ _ ρ g hinj hcont hchart hres
  intro free good
  have hfree : IsOpen free := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨e⟩ := hy
    obtain ⟨i, h, hg⟩ := hchart y e.toLinearMap
    have hy0 : ρ i ⟨y, h⟩ ∉ Module.support (A i) (N i) := by
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
      obtain ⟨φ⟩ := hres i ⟨y, h⟩
      have : Subsingleton (F y ⧸ LinearMap.range (g i ⟨y, h⟩)) := by
        rw [hg, LinearEquiv.range]
        exact Submodule.Quotient.subsingleton_iff.mpr rfl
      have : Subsingleton (IsLocalRing.ResidueField (R y) ⊗[R y]
          (F y ⧸ LinearMap.range (g i ⟨y, h⟩))) :=
        (IsLocalRing.subsingleton_tensorProduct).mpr this
      exact φ.subsingleton
    let W : Set (U i) := ρ i ⁻¹' (Module.support (A i) (N i))ᶜ
    have hW : IsOpen W := (Module.isClosed_support).isOpen_compl.preimage (hcont i)
    refine ⟨Subtype.val '' W, ?_, (U i).isOpen.isOpenMap_subtype_val _ hW, ⟨⟨y, h⟩, hy0, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : Subsingleton (IsLocalRing.ResidueField (R z.val) ⊗[R z.val]
          (F z.val ⧸ LinearMap.range (g i z))) := by
      obtain ⟨φ⟩ := hres i z
      have : Subsingleton ((ρ i z).asIdeal.ResidueField ⊗[A i] N i) := by
        have h2 : ρ i z ∉ Module.support (A i) (N i) := hz
        rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
          not_nontrivial_iff_subsingleton] at h2
        exact h2
      exact φ.symm.subsingleton
    rw [IsLocalRing.subsingleton_tensorProduct, Submodule.Quotient.subsingleton_iff,
      LinearMap.range_eq_top] at hz'
    obtain ⟨b, hb⟩ := hinj z.val
    exact ⟨LinearEquiv.ofBijective _
      (OrzechProperty.bijective_of_surjective_of_injective b _ hb hz')⟩
  have hgood_eq : good = (p.base '' freeᶜ)ᶜ := by
    ext t
    simp only [good, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · intro H y hy hpy
      exact hy (H y hpy)
    · intro H y hpy
      by_contra hc
      exact H y hc hpy
  have hgood : IsOpen good := by
    rw [hgood_eq]
    exact (p.isClosedMap _ hfree.isClosed_compl).isOpen_compl
  refine ⟨hfree, hgood, ⟨q.base '' good, q.isOpenMap _ hgood⟩, ?_⟩
  intro m
  simp only [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, rfl, ht⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨t, ht, rfl⟩
