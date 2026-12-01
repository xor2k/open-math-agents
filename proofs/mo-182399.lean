import OMAStatements.S_mo_182399

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial

/-- A horn in a product is filled by filling its projection in every factor. -/
private theorem kanComplex_product {I : Type} (Y : I → SSet.{0})
    (hY : ∀ i, SSet.KanComplex (Y i)) : SSet.KanComplex (∏ᶜ Y) := by
  classical
  apply SSet.KanComplex.iff.mpr
  intro n k f hf
  have fills (i : I) := (hY i).hornFilling (hf.desc ≫ Limits.Pi.π Y i)
  choose fill hfill using fills
  refine ⟨Limits.Pi.lift fill, fun j hj => Limits.Pi.hom_ext _ _ (fun i => ?_)⟩
  calc
    (SSet.stdSimplex.δ j ≫ Limits.Pi.lift fill) ≫ Limits.Pi.π Y i =
        SSet.stdSimplex.δ j ≫ fill i := by simp
    _ = f j hj ≫ Limits.Pi.π Y i := by
      rw [← SSet.horn.ι_ι k j hj, Category.assoc, ← hfill i, hf.ι_desc_assoc]

/-- The product homotopy uses the same interval coordinate in each factor. -/
private noncomputable def productHomotopy {I : Type} {X Y : I → SSet.{0}}
    {f g : ∀ i, X i ⟶ Y i} (H : ∀ i, SSet.Homotopy (f i) (g i)) :
    SSet.Homotopy (Limits.Pi.map f) (Limits.Pi.map g) where
  h := Limits.Pi.lift fun i => (Limits.Pi.π X i ▷ Δ[1]) ≫ (H i).h
  h₀ := by
    change SSet.ι₀ ≫ _ = Limits.Pi.map f
    apply Limits.Pi.hom_ext
    intro i
    simp
  h₁ := by
    change SSet.ι₁ ≫ _ = Limits.Pi.map g
    apply Limits.Pi.hom_ext
    intro i
    simp
  rel := by
    apply (SSet.Subcomplex.isInitialBot.isInitialObj (tensorRight Δ[1])).hom_ext

theorem OMA.solution : type_of% @OMA.S_mo_182399.main := by
  intro I X Y hY hXY
  classical
  choose f g hf hg using hXY
  refine ⟨kanComplex_product Y hY, Limits.Pi.map f, Limits.Pi.map g, ⟨?_⟩, ⟨?_⟩⟩
  · simpa only [Limits.Pi.map_comp_map, Limits.Pi.map_id] using
      (productHomotopy fun i => (hf i).some)
  · simpa only [Limits.Pi.map_comp_map, Limits.Pi.map_id] using
      (productHomotopy fun i => (hg i).some)
