import OMAStatements.S_mo_132900

open CategoryTheory OMA.S_mo_132900

universe v u

private theorem isIso_of_chart_maps {C : Type u} [Category.{v} C]
    {I : Type u} {P : I → C} (hp : detects P)
    {U : I → Type u} [∀ i, Category.{v} (U i)] (r : ∀ i, C ⥤ U i)
    (hr : ∀ i (X : C), Function.Bijective (fun g : P i ⟶ X => (r i).map g))
    {X Y : C} (f : X ⟶ Y) (hf : ∀ i, IsIso ((r i).map f)) : IsIso f := by
  apply hp f
  intro i
  let := hf i
  let e : ((r i).obj (P i) ⟶ (r i).obj X) ≃ ((r i).obj (P i) ⟶ (r i).obj Y) :=
    (asIso ((r i).map f)).homToEquiv
  apply (Function.Bijective.of_comp_iff' (hr i Y) _).mp
  have h : (fun g : P i ⟶ Y => (r i).map g) ∘ (fun g => g ≫ f) =
      (e : _ → _) ∘ (fun g : P i ⟶ X => (r i).map g) :=
    funext fun g => (r i).map_comp g f
  rw [h]
  exact e.bijective.comp (hr i X)

theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  let (X : C) : IsIso (a.unit.app X) := isIso_of_chart_maps hp r hr _ (fun i => hu i X)
  let (Y : D) : IsIso (a.counit.app Y) := isIso_of_chart_maps hq s hs _ (fun j => hc j Y)
  exact a.toEquivalence.isEquivalence_functor
