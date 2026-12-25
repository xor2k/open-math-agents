import OMAStatements.S_mo_402614

open OMA.S_mo_402614 CategoryTheory MonoidalCategory

namespace OMA.P402614

noncomputable def endSelf (R : Type) [CommRing R] : End (ModuleCat.of R R) ≃+* R where
  toFun f := f.hom (1 : R)
  invFun r := ModuleCat.ofHom (r • LinearMap.id)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := f.hom.map_smul x (1 : R)
    simp only [smul_eq_mul, mul_one] at h
    simp [h, mul_comm]
  right_inv r := by simp
  map_mul' f g := by
    change f.hom (g.hom 1) = f.hom 1 * g.hom 1
    have h := f.hom.map_smul (g.hom 1) (1 : R)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  map_add' f g := rfl

noncomputable def endOfFF {C D : Type _} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) (X : C) : End X ≃+* End (F.obj X) where
  toFun f := F.map f
  invFun g := hF.preimage g
  left_inv f := hF.preimage_map f
  right_inv g := hF.map_preimage g
  map_mul' f g := F.map_comp g f
  map_add' f g := F.map_add

noncomputable def endOfIso {C : Type _} [Category C] [Preadditive C] {X Y : C} (i : X ≅ Y) :
    End X ≃+* End Y where
  toFun f := i.inv ≫ f ≫ i.hom
  invFun g := i.hom ≫ g ≫ i.inv
  left_inv f := by simp
  right_inv g := by simp
  map_mul' f g := by
    change i.inv ≫ (g ≫ f) ≫ i.hom = (i.inv ≫ g ≫ i.hom) ≫ (i.inv ≫ f ≫ i.hom)
    simp
  map_add' f g := by
    change i.inv ≫ (f + g) ≫ i.hom = (i.inv ≫ f ≫ i.hom) + (i.inv ≫ g ≫ i.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]

theorem unitPres (R S : Type) [CommRing R] [CommRing S] (E : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (h : Nonempty (E.functor.obj (ModuleCat.of R R) ≅ ModuleCat.of S S)) : Nonempty (R ≃+* S) := by
  obtain ⟨i⟩ := h
  haveI : E.functor.Additive := by
    first
    | exact Functor.additive_of_preservesBinaryBiproducts E.functor
    | exact Functor.additive_of_preserves_binary_products E.functor
    | exact Functor.additive_of_preservesBinaryProducts E.functor
    | exact E.additive_functor
    | exact Equivalence.additive_functor E
  exact ⟨(endSelf R).symm.trans ((endOfFF E.functor E.fullyFaithfulFunctor _).trans
    ((endOfIso i).trans (endSelf S)))⟩

end OMA.P402614

open OMA.P402614 in
theorem OMA.solution : type_of% @OMA.S_mo_402614.main := by
  refine ⟨fun R _ => ⟨endSelf R, fun _ => rfl⟩, unitPres, ?_⟩
  intro R S _ _ E hE
  apply unitPres R S E
  exact ⟨(Functor.Monoidal.εIso E.functor).symm⟩
