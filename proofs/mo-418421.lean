import OMAStatements.S_mo_418421
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_418421
universe u v

variable {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]

theorem wext {W : J ⥤ Type v} {D : J ⥤ C} {X : C} {c d : WeightedCone W D X}
    (h : ∀ j w, c.leg j w = d.leg j w) : c = d := by
  cases c; cases d
  congr
  funext j w
  exact h j w

theorem precomp_id {W : J ⥤ Type v} {D : J ⥤ C} {X : C} (c : WeightedCone W D X) :
    c.precomp (𝟙 X) = c := wext fun _ _ => Category.id_comp _

theorem precomp_comp {W : J ⥤ Type v} {D : J ⥤ C} {X Y Z : C} (c : WeightedCone W D X)
    (f : Y ⟶ X) (g : Z ⟶ Y) : c.precomp (g ≫ f) = (c.precomp f).precomp g :=
  wext fun _ _ => Category.assoc _ _ _

theorem uniq (W : J ⥤ Type v) (D : J ⥤ C) (L₁ L₂ : C) (c₁ : WeightedCone W D L₁)
    (c₂ : WeightedCone W D L₂) (h₁ : IsWeightedLimit W D L₁ c₁)
    (h₂ : IsWeightedLimit W D L₂ c₂) : ∃! e : L₁ ≅ L₂, c₂.precomp e.hom = c₁ := by
  obtain ⟨f, hf, hfu⟩ := h₂ L₁ c₁
  obtain ⟨g, hg, -⟩ := h₁ L₂ c₂
  refine ⟨⟨f, g, ?_, ?_⟩, hf, ?_⟩
  · refine (h₁ L₁ c₁).unique ?_ (precomp_id c₁)
    rw [precomp_comp, hg, hf]
  · refine (h₂ L₂ c₂).unique ?_ (precomp_id c₂)
    rw [precomp_comp, hf, hg]
  · intro e he
    exact Iso.ext (hfu e.hom he)

theorem conical (D : J ⥤ C) (L : C) (c : WeightedCone (constUnitWeight J) D L) :
    IsWeightedLimit (constUnitWeight J) D L c ↔ IsConicalLimit D L
      ⟨fun j => c.leg j (show (constUnitWeight J).obj j from PUnit.unit),
       fun u => (c.naturality u (show (constUnitWeight J).obj _ from PUnit.unit)).symm⟩ := by
  constructor
  · intro h X d
    obtain ⟨f, hf, hu⟩ := h X ⟨fun j _ => d.leg j, fun u _ => (d.w u).symm⟩
    refine ⟨f, fun j => ?_, fun g hg => hu g (wext fun j w => hg j)⟩
    exact congrArg (fun e : WeightedCone (constUnitWeight J) D X => e.leg j PUnit.unit) hf
  · intro h X d
    obtain ⟨f, hf, hu⟩ := h X ⟨fun j => d.leg j PUnit.unit,
      fun u => (d.naturality u PUnit.unit).symm⟩
    refine ⟨f, wext fun j w => hf j, fun g hg => hu g fun j => ?_⟩
    exact congrArg (fun e : WeightedCone (constUnitWeight J) D X => e.leg j PUnit.unit) hg

theorem yoneda (D : J ⥤ C) (j₀ : J) :
    IsWeightedLimit (repWeight j₀) D (D.obj j₀) (yonedaCone D j₀) := by
  intro X d
  refine ⟨d.leg j₀ (𝟙 j₀), wext fun j w => ?_, fun g hg => ?_⟩
  · refine (d.naturality (show j₀ ⟶ j from w) (𝟙 j₀)).symm.trans ?_
    exact congrArg (d.leg j) (Category.id_comp (show j₀ ⟶ j from w))
  · have h := congrArg (fun e : WeightedCone (repWeight j₀) D X => e.leg j₀ (𝟙 j₀)) hg
    refine Eq.trans ?_ h
    change g = g ≫ D.map (𝟙 j₀)
    rw [D.map_id, Category.comp_id]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_418421.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J _ C _ W D L₁ L₂ c₁ c₂ h₁ h₂
    exact OMA_Helpers.uniq W D L₁ L₂ c₁ c₂ h₁ h₂
  · intro J _ C _ D L c
    exact OMA_Helpers.conical D L c
  · intro J _ C _ D j₀
    exact OMA_Helpers.yoneda D j₀
  · intro J _ C _ W D L c h A
    exact ⟨Equiv.ofBijective (fun f => c.precomp f)
      ⟨fun f g hfg => (h A (c.precomp g)).unique hfg rfl, fun d => (h A d).exists⟩⟩
  · intro J _ C _ F G
    exact ⟨⟨fun α => ⟨α.app, fun u => α.naturality u⟩,
      fun α => ⟨α.1, fun _ _ u => α.2 u⟩, fun _ => rfl, fun _ => rfl⟩⟩
