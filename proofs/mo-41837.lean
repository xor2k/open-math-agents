import OMAStatements.S_mo_41837

open OMA.S_mo_41837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have hp : ([1] : List ℕ).Perm (List.range' 1 1) := by
    exact List.Perm.refl _
  have hw : winningOpeningBid 1 [] 2 2 = true := by
    rfl
  rcases h 1 2 1 [] 2 hp (by decide) hw with he | he <;> omega
