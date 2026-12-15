import OMAStatements.S_mo_243795
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

open CategoryTheory Limits

universe u

namespace OMA.Helpers

set_option maxHeartbeats 1000000 in
private theorem separator {C : Type u} [SmallCategory C]
    {A : Type (u + 1)} [Category.{u} A] [Abelian A] [HasColimitsOfSize.{u, u} A]
    {F : (Cᵒᵖ ⥤ Type u) ⥤ A} {G : A ⥤ Cᵒᵖ ⥤ Type u} [G.Faithful]
    (adj : F ⊣ G) : HasSeparator A := by
  let S := fun X : C => F.obj (yoneda.obj X)
  have h : ObjectProperty.IsSeparating (.ofObj S) := by
    intro M N f g hfg
    apply G.map_injective
    apply NatTrans.ext
    funext X
    ext x
    let a : yoneda.obj X.unop ⟶ G.obj M := yonedaEquiv.symm x
    have e : a ≫ G.map f = a ≫ G.map g := by
      apply (adj.homEquiv _ _).symm.injective
      simpa only [← Adjunction.homEquiv_naturality_right_symm] using
        hfg _ (ObjectProperty.ofObj_apply S X.unop) ((adj.homEquiv _ _).symm a)
    simpa only [yonedaEquiv_comp, a, Equiv.apply_symm_apply] using! congrArg yonedaEquiv e
  exact ⟨_, h.isSeparator_coproduct⟩

set_option maxHeartbeats 1000000 in
private theorem sheaf {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have : HasSeparator (SheafOfModules.{u} R) :=
    separator ((PresheafOfModules.freeAdjunction R.obj).comp adj)
  have : AB5OfSize.{u, u} (SheafOfModules.{u} R) := by
    constructor
    intro K _ _
    have : HasExactColimitsOfShape K (PresheafOfModules.{u} R.obj) :=
      HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf R.obj)
    exact adj.hasExactColimitsOfShape K
  exact {}

set_option maxHeartbeats 1000000 in
private theorem transfer {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [IsGrothendieckAbelian.{u} A] {Q : Type (u + 1)} [Category.{u} Q] [Abelian Q]
    (ι : Q ⥤ A) [ι.Full] [ι.Faithful] [PreservesFiniteLimits ι]
    [HasFilteredColimitsOfSize.{u, u} Q] [PreservesFilteredColimitsOfSize.{u, u} ι]
    [HasSeparator Q] : IsGrothendieckAbelian.{u} Q := by
  have : HasColimitsOfSize.{u, u} Q := has_colimits_of_finite_and_filtered
  have : AB5OfSize.{u, u} Q := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J ι⟩
  exact {}

end OMA.Helpers

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_243795.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro C _ J R
    have h := OMA.Helpers.sheaf R
    exact ⟨h, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro D _
    exact ⟨inferInstance, inferInstance⟩
  · intro A _ _ _ Q _ _ ι _ _ _ _ _ _
    have h := OMA.Helpers.transfer ι
    exact ⟨h, inferInstance⟩
  · intro C _ J R
    have h := OMA.Helpers.sheaf R
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro K n _
      obtain ⟨L, f, hf, hL, hge⟩ :=
        CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
      exact ⟨L, f, hf, CochainComplex.isKInjective_of_injective L n, hL⟩
    · intro _ K L _
      exact CochainComplex.IsKInjective.Qh_map_bijective
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) L
    · intro K L n _ _ f
      obtain ⟨M, hM, ι, π, hi, hq, hπ, hfac⟩ := CochainComplex.Plus.modelCategoryQuillen.cm5a f n
      exact ⟨M, ι, π, hM, hi, hq, hπ, hfac⟩
