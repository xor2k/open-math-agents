import OMAStatements.S_mo_513673

open OMA.S_mo_513673 CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_513673.main := by
  intro C _ hC
  have P : ∀ b : C, HasBinaryProduct b b → ∀ (a : C) (f g : a ⟶ b), f = g := by
    intro b _ a f g
    have e : (b ⨯ b) = b := hC.2 _ _ prod.fst (prod.lift (𝟙 b) (𝟙 b))
    have aux : ∀ (P : C), P = b → ∀ (p q : P ⟶ b) (m : b ⟶ P),
        m ≫ p = 𝟙 b → m ≫ q = 𝟙 b → p = q := by
      intro P h p q m h1 h2
      subst h
      rw [hC.1 _ m, Category.id_comp] at h1 h2
      rw [h1, h2]
    have key : (prod.fst : (b ⨯ b) ⟶ b) = prod.snd :=
      aux _ e _ _ (prod.lift (𝟙 b) (𝟙 b)) (prod.lift_fst _ _) (prod.lift_snd _ _)
    calc f = prod.lift f g ≫ prod.fst := (prod.lift_fst f g).symm
      _ = prod.lift f g ≫ prod.snd := by rw [key]
      _ = g := prod.lift_snd f g
  have Q : ∀ a : C, HasBinaryCoproduct a a → ∀ (b : C) (f g : a ⟶ b), f = g := by
    intro a _ b f g
    have e : (a ⨿ a) = a := hC.2 _ _ (coprod.desc (𝟙 a) (𝟙 a)) coprod.inl
    have aux : ∀ (P : C), P = a → ∀ (p q : a ⟶ P) (m : P ⟶ a),
        p ≫ m = 𝟙 a → q ≫ m = 𝟙 a → p = q := by
      intro P h p q m h1 h2
      subst h
      rw [hC.1 _ m, Category.comp_id] at h1 h2
      rw [h1, h2]
    have key : (coprod.inl : a ⟶ (a ⨿ a)) = coprod.inr :=
      aux _ e _ _ (coprod.desc (𝟙 a) (𝟙 a)) (coprod.inl_desc _ _) (coprod.inr_desc _ _)
    calc f = coprod.inl ≫ coprod.desc f g := (coprod.inl_desc f g).symm
      _ = coprod.inr ≫ coprod.desc f g := by rw [key]
      _ = g := coprod.inr_desc f g
  refine ⟨P, Q, ?_, ?_⟩
  · intro a b f g hfg
    exact ⟨fun h => hfg (P b h a f g), fun h => hfg (Q a h b f g)⟩
  · intro _ a b
    exact ⟨fun f g => P b inferInstance a f g⟩
