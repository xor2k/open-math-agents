import OMAStatements.S_mo_403014
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj
open OMA.S_mo_403014 (globalMul)

namespace OMA.Mo403014

private theorem fold {C : Type} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {X Y : C} (f g : Y ⟶ X) :
    biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g := by
  simp [biprod.lift_desc]

private theorem globalLaws {C : Type} [Category C] [MonoidalCategory C]
    (R : C) [MonObj R] (f g h : 𝟙_ C ⟶ R) :
    globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) ∧
    globalMul R η[R] f = f ∧ globalMul R f η[R] = f := by
  let : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
  have hm (a b : Conv (𝟙_ C) R) : a * b = globalMul R a b := by
    unfold globalMul
    rw [Conv.mul_eq, tensorHom_def a b, Category.assoc] <;> rfl
  have hu : (1 : Conv (𝟙_ C) R) = η[R] := by
    exact Category.id_comp _
  refine ⟨?_, ?_, ?_⟩
  · let a : Conv (𝟙_ C) R := f
    let b : Conv (𝟙_ C) R := g
    let c : Conv (𝟙_ C) R := h
    have H := _root_.mul_assoc a b c
    rw [hm (a * b) c, hm a (b * c), hm a b, hm b c] at H
    exact H
  · have H := _root_.one_mul (M := Conv (𝟙_ C) R) f
    rw [hm 1 f, hu] at H
    exact H
  · have H := _root_.mul_one (M := Conv (𝟙_ C) R) f
    rw [hm f 1, hu] at H
    exact H

private theorem eh {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X : C) (m₁ m₂ : MonObj X)
    (hu : m₁.one = m₂.one)
    (hi : (m₁.mul ⊗ₘ m₁.mul) ≫ m₂.mul =
      tensorμ X X X X ≫ (m₂.mul ⊗ₘ m₂.mul) ≫ m₁.mul) :
    m₁.mul = m₂.mul ∧ (β_ X X).hom ≫ m₁.mul = m₁.mul := by
  have l₁ : (m₁.one ⊗ₘ 𝟙 X) ≫ m₁.mul = (λ_ X).hom := by
    simp [tensorHom_def]
  have r₁ : (𝟙 X ⊗ₘ m₁.one) ≫ m₁.mul = (ρ_ X).hom := by
    simp [tensorHom_def']
  have l₂ : (m₁.one ⊗ₘ 𝟙 X) ≫ m₂.mul = (λ_ X).hom := by
    rw [hu]
    simp [tensorHom_def]
  have r₂ : (𝟙 X ⊗ₘ m₁.one) ≫ m₂.mul = (ρ_ X).hom := by
    rw [hu]
    simp [tensorHom_def']
  have t₁ : tensorμ X (𝟙_ C) (𝟙_ C) X = 𝟙 _ := by
    have b : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id]
    simp [tensorμ, b]
  have t₂ :
      tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom) =
      ((λ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (β_ X X).hom := by
    unfold tensorμ
    monoidal
  have he : m₁.mul = m₂.mul := by
    have H := congrArg (fun k => ((𝟙 X ⊗ₘ m₁.one) ⊗ₘ (m₁.one ⊗ₘ 𝟙 X)) ≫ k) hi
    simp only [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      r₁, l₁, r₂, l₂, t₁, Category.id_comp] at H
    exact (cancel_epi ((ρ_ X).hom ⊗ₘ (λ_ X).hom)).mp H.symm
  have H := congrArg (fun k => ((m₁.one ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ m₁.one)) ≫ k) hi
  simp only [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    r₁, l₁, r₂, l₂] at H
  rw [← Category.assoc (tensorμ (𝟙_ C) X X (𝟙_ C)), t₂, Category.assoc, ← he] at H
  exact ⟨he, (cancel_epi ((λ_ X).hom ⊗ₘ (ρ_ X).hom)).mp H.symm⟩

end OMA.Mo403014

open OMA.Mo403014 in
theorem OMA.solution : type_of% @OMA.S_mo_403014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ _ X Y f g
    simp only [fold, true_and]
    exact add_comm g f
  · intro C _ _ _ _ R _ f g h
    obtain ⟨ha, hl, hr⟩ := globalLaws R f g h
    refine ⟨ha, hl, hr, ?_, ?_⟩
    · simp [globalMul, tensorHom_def, Preadditive.add_comp, Preadditive.comp_add]
    · simp [globalMul, tensorHom_def', Preadditive.add_comp, Preadditive.comp_add]
  · intro C _ _ _ _ _ R X Y _ f g h
    constructor
    · simp [tensorHom_def, Preadditive.add_comp]
    · simp [tensorHom_def', Preadditive.add_comp]
  · intro C _ _ _ X m₁ m₂
    exact eh X m₁ m₂
