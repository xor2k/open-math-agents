import OMAStatements.S_mo_507285
import Mathlib

namespace MoYon
open CategoryTheory Opposite

def hm {C : Type} [SmallCategory C] [Preadditive C] (X : C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{0})
    [F.Additive] (f : F.obj (op X)) (Y : Cᵒᵖ) : (Y.unop ⟶ X) →+ F.obj Y where
  toFun φ := F.map φ.op f
  map_zero' := by
    rw [Limits.op_zero, F.map_zero]; rfl
  map_add' := by
    intro a b
    rw [op_add, F.map_add]; rfl

def lift {C : Type} [SmallCategory C] [Preadditive C] (X : C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{0})
    [F.Additive] (f : F.obj (op X)) : preadditiveYoneda.obj X ⟶ F where
  app Y := AddCommGrpCat.ofHom (hm X F f Y)
  naturality := by
    intro Y Z k
    refine AddCommGrpCat.ext (fun (φ : Y.unop ⟶ X) => ?_)
    show F.map (k.unop ≫ φ).op f = F.map k (F.map φ.op f)
    rw [show (k.unop ≫ φ).op = φ.op ≫ k from rfl, F.map_comp]; rfl

end MoYon

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨f, hf⟩ := he (op X) (h.app (op X) (𝟙 X))
  refine ⟨MoYon.lift X F f, ?_⟩
  have key : ∀ (Y : C) (ψ : Y ⟶ X), e.app (op Y) (F.map ψ.op f) = h.app (op Y) ψ := by
    intro Y ψ
    have h1 := NatTrans.naturality_apply e ψ.op f
    have h2 := NatTrans.naturality_apply h ψ.op (𝟙 X)
    refine h1.trans ?_
    rw [hf]
    refine h2.symm.trans ?_
    congr 1
    show ψ ≫ 𝟙 X = ψ
    simp
  ext Y φ
  exact key Y.unop φ
