import OMAStatements.S_mo_447365

namespace OMA.P_mo_447365

open OMA.S_mo_447365
open scoped TensorProduct

/-- Currying a `G`-invariant pairing with a smooth representation in the first variable
gives an intertwining map into the smooth dual of the second representation. -/
private noncomputable def curryEquiv
    {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρV : Representation ℂ G V) (ρW : Representation ℂ G W) (smoothW : IsSmooth ρW) :
    Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) ≃ₗ[ℂ]
      Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation := by
  let Pairing := Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)
  let SmoothDual := contragredient ρV
  let Hom := Representation.IntertwiningMap ρW SmoothDual.toRepresentation
  have curry_commutes (f : Pairing) (g : G) (w : W) :
      TensorProduct.curry f.toLinearMap (ρW g w) =
        ρV.dual g (TensorProduct.curry f.toLinearMap w) := by
    apply LinearMap.ext
    intro v
    change f (ρW g w ⊗ₜ[ℂ] v) = f (w ⊗ₜ[ℂ] ρV g⁻¹ v)
    simpa only [Representation.tprod_apply, TensorProduct.map_tmul,
      Representation.trivial_apply, Representation.self_inv_apply] using
      f.isIntertwining (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) g
        (w ⊗ₜ[ℂ] ρV g⁻¹ v)
  let curry (f : Pairing) : Hom := by
    refine ⟨LinearMap.codRestrict SmoothDual.toSubmodule (TensorProduct.curry f.toLinearMap)
      ?_, ?_⟩
    · intro w
      obtain ⟨H, hH⟩ := smoothW w
      refine ⟨H, fun g hg => ?_⟩
      simpa only [hH g hg] using (curry_commutes f g w).symm
    · intro g
      exact LinearMap.ext fun w => Subtype.ext (curry_commutes f g w)
  let uncurry (f : Hom) : Pairing := by
    refine ⟨TensorProduct.lift (SmoothDual.toSubmodule.subtype.comp f.toLinearMap), ?_⟩
    intro g
    apply TensorProduct.ext'
    intro w v
    have h := congrArg (fun z : SmoothDual.toSubmodule => z.val (ρV g v))
      (f.isIntertwining ρW SmoothDual.toRepresentation g w)
    change (f (ρW g w)).val (ρV g v) = (f w).val (ρV g⁻¹ (ρV g v)) at h
    simp only [Representation.inv_self_apply] at h
    simpa only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, Submodule.subtype_apply,
      Representation.trivial_apply, Representation.IntertwiningMap.toLinearMap_apply] using h
  exact
    { toFun := curry
      invFun := uncurry
      left_inv := by
        intro f
        apply Representation.IntertwiningMap.ext
        exact TensorProduct.ext' fun w v => rfl
      right_inv := by
        intro f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        exact Subtype.ext rfl
      map_add' := by
        intro f g
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        exact Subtype.ext rfl
      map_smul' := by
        intro c f
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro w
        exact Subtype.ext rfl }

end OMA.P_mo_447365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447365.main) := by
  rintro ⟨G, _, _, _, _, _, _, V, W, _, _, _, _, ρV, ρW, _, smoothW, h⟩
  exact h.false (OMA.P_mo_447365.curryEquiv ρV ρW smoothW)
