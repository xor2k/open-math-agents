import OMAStatements.S_mo_513430

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_513430.main := by
  intro C _ _ G A B X hG p _ j h
  have sep : ∀ ⦃Y Z : C⦄ (f g : Y ⟶ Z), (∀ k : G ⟶ Y, k ≫ f = k ≫ g) → f = g := by
    first
    | exact hG.def
    | exact (isSeparator_def G).1 hG
    | exact (isSeparator_def _).1 hG
    | exact fun Y Z f g hfg => hG f g (fun H hH k => by cases hH; exact hfg k)
  have hmono : Mono (pullback.snd p j) := by
    constructor
    intro Y f g hfg
    apply sep
    intro k
    apply pullback.hom_ext
    · apply h (k ≫ g ≫ pullback.snd p j)
      · simp only [Category.assoc, pullback.condition]
        rw [reassoc_of% hfg]
      · simp only [Category.assoc, pullback.condition]
    · simp only [Category.assoc, hfg]
  haveI : IsIso (pullback.snd p j) := by
    first
    | exact isIso_of_mono_of_strongEpi _
    | (haveI : StrongEpi (pullback.snd p j) := strongEpi_of_isRegularEpi _
       exact isIso_of_mono_of_strongEpi _)
    | exact isIso_of_mono_of_isRegularEpi _
  have hs : (inv (pullback.snd p j) ≫ pullback.fst p j) ≫ p = j := by
    simp only [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨inv (pullback.snd p j) ≫ pullback.fst p j, hs, fun t ht => ?_⟩
  apply sep
  intro k
  exact h k (k ≫ t) (k ≫ _) (by rw [Category.assoc, ht]) (by rw [Category.assoc, hs])
