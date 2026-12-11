import OMAStatements.S_mo_308508

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
open OMA.S_mo_308508

theorem OMA.solution : type_of% @OMA.S_mo_308508.main := by
  intro G _ _ D _ F i hunit hleft hnat hmul
  let E (A B : G) : Br A B → (F.obj A ⟶ F.obj B) :=
    Quot.lift (fun p : Rep A B => i p.1 A ≫ F.map p.2) (by
      intro p q hpq
      obtain ⟨g, hg⟩ := hpq
      rw [← hg, F.map_comp, ← Category.assoc, hleft])
  have eval (A B X : G) (f : X ⊗ A ⟶ B) :
      E A B (mk X f) = i X A ≫ F.map f := rfl
  refine ⟨E, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f
    rw [eval, F.map_comp, ← Category.assoc, hunit, Category.id_comp]
  · intro X A
    rw [eval, F.map_id, Category.comp_id]
  · intro A B C X Y f g
    simp only [eval, F.map_comp, Category.assoc]
    rw [← Category.assoc (F.map f), hnat Y _ _ f]
    simp only [Category.assoc]
    rw [← Category.assoc (i X A), hmul]
    simp only [Category.assoc]
  · intro E' hE'
    obtain ⟨hmap, hins, hcomp⟩ := hE'
    funext A B q
    refine Quot.inductionOn q ?_
    rintro ⟨X, f⟩
    change E' A B (mk X f) = E A B (mk X f)
    have hc := hcomp A (X ⊗ A) B X (𝟙_ G) (𝟙 (X ⊗ A))
      ((λ_ (X ⊗ A)).hom ≫ f)
    simp only [whiskerLeft_id, Category.id_comp] at hc
    have heq : mk (A := A) (B := B) (𝟙_ G ⊗ X)
        ((α_ (𝟙_ G) X A).hom ≫ (λ_ (X ⊗ A)).hom ≫ f) = mk X f := by
      apply Quot.sound
      refine ⟨(λ_ X).hom, ?_⟩
      change ((λ_ X).hom ▷ A) ≫ f =
        (α_ (𝟙_ G) X A).hom ≫ (λ_ (X ⊗ A)).hom ≫ f
      have hw : (λ_ X).hom ▷ A =
          (α_ (𝟙_ G) X A).hom ≫ (λ_ (X ⊗ A)).hom := by
        first | exact leftUnitor_tensor_hom X A | exact (leftUnitor_tensor_hom X A).symm | monoidal
      rw [hw, Category.assoc]
    rw [heq, hins, hmap] at hc
    rw [eval]
    exact hc
