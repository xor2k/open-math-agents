import OMAStatements.S_mo_218630

open OMA.S_mo_218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have inj (x : Conf M k) :
      Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ h
    apply inv_injective
    apply Equiv.ext
    intro i
    apply x.2
    exact congrFun (congrArg Subtype.val h) i
  refine ⟨fun x => rfl, fun σ τ x => rfl, ?_, ?_⟩
  · intro σ x h
    exact inj x (a₁ := σ) (a₂ := 1) h
  · intro x
    rw [Nat.card_range_of_injective (inj x), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
