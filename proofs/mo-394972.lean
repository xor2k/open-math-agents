import OMAStatements.S_mo_394972

open OMA.S_mo_394972

theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨id, fun X hX => by simpa using hX⟩
  · rintro A B C ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨G ∘ F, fun X hX => ?_⟩
    simpa only [Set.image_image, Function.comp_def] using hG _ (hF X hX)
  · rintro A B ⟨F, hF⟩ hA
    unfold minCard
    apply le_csInf (hA.image _)
    rintro _ ⟨X, hX, rfl⟩
    refine le_trans ?_ (Cardinal.mk_image_le (f := F) (s := X))
    exact csInf_le (OrderBot.bddBelow _) ⟨F '' X, hF X hX, rfl⟩
