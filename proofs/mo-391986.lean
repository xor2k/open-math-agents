import OMAStatements.S_mo_391986

open OMA.S_mo_391986
open CategoryTheory MonoidalCategory

namespace OMA.P_mo_391986

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w₁ w₂ t₁ t₂

section Snake

variable {D : Type t₂} [Category.{w₂} D] [MonoidalCategory D]

/-- Two pairings (unit, counit) on (A, B) and on (A', B'), each satisfying the snake identity on
its first object, and morphisms f : A ⟶ A', g : B ⟶ B' compatible with units and counits.
Then f is invertible; the inverse is the mate of g. -/
theorem snake_isIso {A B A' B' : D}
    (η : 𝟙_ D ⟶ A ⊗ B) (ε : B ⊗ A ⟶ 𝟙_ D)
    (η' : 𝟙_ D ⟶ A' ⊗ B') (ε' : B' ⊗ A' ⟶ 𝟙_ D)
    (f : A ⟶ A') (g : B ⟶ B')
    (h1 : η ≫ (f ⊗ₘ g) = η')
    (h2 : (g ⊗ₘ f) ≫ ε' = ε)
    (z : η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε = (λ_ A).hom ≫ (ρ_ A).inv)
    (z' : η' ▷ A' ≫ (α_ A' B' A').hom ≫ A' ◁ ε' = (λ_ A').hom ≫ (ρ_ A').inv) :
    IsIso f := by
  rw [MonoidalCategory.tensorHom_def] at h1
  rw [MonoidalCategory.tensorHom_def'] at h2
  refine ⟨⟨(λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ A ◁ ε' ≫ (ρ_ A).hom, ?_, ?_⟩⟩
  · calc f ≫ (λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ A ◁ ε' ≫ (ρ_ A).hom
        = (λ_ A).inv ≫ (𝟙_ D ◁ f ≫ η ▷ A') ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ A ◁ ε' ≫
            (ρ_ A).hom := by monoidal
      _ = (λ_ A).inv ≫ (η ▷ A ≫ (A ⊗ B) ◁ f) ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ A ◁ ε' ≫
            (ρ_ A).hom := by rw [MonoidalCategory.whisker_exchange η f]
      _ = (λ_ A).inv ≫ (η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((B ◁ f ≫ g ▷ A') ≫ ε')) ≫
            (ρ_ A).hom := by monoidal
      _ = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom := by rw [h2, z]
      _ = 𝟙 A := by simp
  · calc ((λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ A ◁ ε' ≫ (ρ_ A).hom) ≫ f
        = (λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫ (A ◁ ε' ≫ f ▷ 𝟙_ D) ≫
            (ρ_ A').hom := by monoidal
      _ = (λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ A ◁ (g ▷ A') ≫
            (f ▷ (B' ⊗ A') ≫ A' ◁ ε') ≫ (ρ_ A').hom := by rw [MonoidalCategory.whisker_exchange f ε']
      _ = (λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ (A ◁ (g ▷ A') ≫ f ▷ (B' ⊗ A')) ≫
            A' ◁ ε' ≫ (ρ_ A').hom := by simp only [Category.assoc]
      _ = (λ_ A').inv ≫ η ▷ A' ≫ (α_ A B A').hom ≫ (f ▷ (B ⊗ A') ≫ A' ◁ (g ▷ A')) ≫
            A' ◁ ε' ≫ (ρ_ A').hom := by rw [MonoidalCategory.whisker_exchange f (g ▷ A')]
      _ = (λ_ A').inv ≫ ((η ≫ f ▷ B ≫ A' ◁ g) ▷ A' ≫ (α_ A' B' A').hom ≫ A' ◁ ε') ≫
            (ρ_ A').hom := by monoidal
      _ = (λ_ A').inv ≫ ((λ_ A').hom ≫ (ρ_ A').inv) ≫ (ρ_ A').hom := by rw [h1, z']
      _ = 𝟙 A' := by simp

end Snake

section Functors

variable {C : Type t₁} [Category.{w₁} C] [MonoidalCategory C]
  {D : Type t₂} [Category.{w₂} D] [MonoidalCategory D]

/-- A strong monoidal functor sends an exact pairing to a pairing satisfying the snake identity. -/
theorem map_snake (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
      F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) =
      (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  calc (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫ (α_ (F.obj X) (F.obj Y) (F.obj X)).hom ≫
        F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
      = ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫
          F.map (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫
          δ F X (𝟙_ C) ≫ F.obj X ◁ η F := by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator, Category.assoc,
          Functor.Monoidal.μ_δ_assoc, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp]
    _ = ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map ((λ_ X).hom ≫ (ρ_ X).inv) ≫
          δ F X (𝟙_ C) ≫ F.obj X ◁ η F := by
        rw [ExactPairing.evaluation_coevaluation X Y]
    _ = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
        simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor,
          Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
          Functor.Monoidal.whiskerRight_ε_η_assoc, Functor.Monoidal.whiskerLeft_ε_η,
          Category.comp_id]

variable (F G : C ⥤ D) [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Compatibility of a monoidal transformation with the inverse tensorators. -/
theorem delta_comp (X Y : C) :
    δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
  rw [← cancel_epi (μ F X Y), ← cancel_mono (μ G X Y)]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  exact (NatTrans.IsMonoidal.tensor (τ := τ) X Y).symm

/-- Compatibility of a monoidal transformation with the inverse unit maps. -/
theorem unit_comp : τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc (τ := τ)]
  simp only [Functor.Monoidal.ε_η]

/-- The component of a monoidal transformation at an object with a right dual is invertible. -/
theorem app_isIso (X Y : C) [ExactPairing X Y] : IsIso (τ.app X) := by
  refine snake_isIso (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) (μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
    (ε G ≫ G.map (η_ X Y) ≫ δ G X Y) (μ G Y X ≫ G.map (ε_ X Y) ≫ η G)
    (τ.app X) (τ.app Y) ?_ ?_ (map_snake F X Y) (map_snake G X Y)
  · calc (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (τ.app X ⊗ₘ τ.app Y)
        = ε F ≫ F.map (η_ X Y) ≫ τ.app (X ⊗ Y) ≫ δ G X Y := by
          simp only [Category.assoc, delta_comp F G τ X Y]
      _ = ε F ≫ τ.app (𝟙_ C) ≫ G.map (η_ X Y) ≫ δ G X Y := by
          rw [τ.naturality_assoc]
      _ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y := by
          rw [NatTrans.IsMonoidal.unit_assoc (τ := τ)]
  · calc (τ.app Y ⊗ₘ τ.app X) ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G
        = μ F Y X ≫ τ.app (Y ⊗ X) ≫ G.map (ε_ X Y) ≫ η G := by
          rw [NatTrans.IsMonoidal.tensor_assoc (τ := τ)]
      _ = μ F Y X ≫ F.map (ε_ X Y) ≫ τ.app (𝟙_ C) ≫ η G := by
          rw [τ.naturality_assoc]
      _ = μ F Y X ≫ F.map (ε_ X Y) ≫ η F := by
          rw [unit_comp F G τ]

end Functors

end OMA.P_mo_391986

theorem OMA.solution : type_of% @OMA.S_mo_391986.main := by
  intro C D _ _ _ _ _ F G _ _ τ _
  have h : ∀ X : C, IsIso (τ.app X) := fun X =>
    OMA.P_mo_391986.app_isIso F G τ X (HasRightDual.rightDual X)
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  have : NatTrans.IsMonoidal (asIso τ).hom := ‹NatTrans.IsMonoidal τ›
  exact ⟨inv τ, IsIso.hom_inv_id τ, IsIso.inv_hom_id τ,
    (inferInstance : NatTrans.IsMonoidal (asIso τ).inv)⟩
