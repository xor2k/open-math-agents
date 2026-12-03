import OMAStatements.S_mo_202877
open OMA.S_mo_202877
open CategoryTheory

namespace OMA.Mo202877

structure InfiniteCategory where
  index : ℕ

instance : SmallCategory InfiniteCategory where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def collapse : InfiniteCategory ⥤ SingleObj (PUnit : Type) where
  obj _ := SingleObj.star (PUnit : Type)
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

def expand : SingleObj (PUnit : Type) ⥤ InfiniteCategory where
  obj _ := ⟨0⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

def collapseEquivalence : InfiniteCategory ≌ SingleObj (PUnit : Type) where
  functor := collapse
  inverse := expand
  unitIso := NatIso.ofComponents (fun _ =>
    { hom := PUnit.unit
      inv := PUnit.unit
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ =>
    { hom := PUnit.unit
      inv := PUnit.unit
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)
  functor_unitIso_comp _ := rfl

lemma notFiniteMorphisms (C : Type) [SmallCategory C]
    (e : ℕ → C) (he : Function.Injective e) :
    ¬ Finite (Σ (X : C) (Y : C), X ⟶ Y) := by
  intro h
  apply Infinite.not_finite (α := ℕ)
  exact @Finite.of_injective _ _ h
    (fun n => (⟨e n, e n, 𝟙 (e n)⟩ : Σ (X : C) (Y : C), X ⟶ Y))
    (fun _ _ hEq => he (congrArg Sigma.fst hEq))

lemma gOfUnit (V : MonClass) (hV : V PUnit) (C : Type) [SmallCategory C] :
    g V C := by
  intro U hU hGenerators
  exact False.elim (notFiniteMorphisms InfiniteCategory InfiniteCategory.mk
    (fun _ _ h => congrArg InfiniteCategory.index h)
    (hU.finite InfiniteCategory
      (hGenerators InfiniteCategory ⟨PUnit, inferInstance, hV, ⟨collapseEquivalence⟩⟩)))

lemma catSDOfUnit (V W : MonClass) (hV : V PUnit) (hW : W PUnit)
    (C : Type) [SmallCategory C] : CatSD (g V) (g W) C := by
  intro U hU hGenerators
  let F : InfiniteCategory ⥤ Cat.{0, 0} :=
    (Functor.const InfiniteCategory).obj (Cat.of (SingleObj (PUnit : Type)))
  let e : ℕ → Grothendieck F := fun n => ⟨⟨n⟩, SingleObj.star (PUnit : Type)⟩
  have he : Function.Injective e := by
    intro x y h
    exact congrArg (fun z : Grothendieck F => z.base.index) h
  have hG : U (Grothendieck F) :=
    hGenerators (Grothendieck F)
      ⟨InfiniteCategory, inferInstance, F, gOfUnit W hW InfiniteCategory,
        (fun c => gOfUnit V hV (F.obj c)), ⟨CategoryTheory.Equivalence.refl⟩⟩
  exact False.elim (notFiniteMorphisms (Grothendieck F) e he (hU.finite _ hG))

end OMA.Mo202877

theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  intro V W hV hW
  funext C inst
  apply propext
  constructor
  · intro _
    exact OMA.Mo202877.catSDOfUnit V W hV.unit hW.unit C
  · intro _
    have h : MonSD V W PUnit := fun _ hU _ => hU.unit
    exact OMA.Mo202877.gOfUnit (MonSD V W) h C
