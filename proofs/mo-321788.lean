import OMAStatements.S_mo_321788

theorem OMA.solution : type_of% @OMA.S_mo_321788.main := by
  let d := (AddMonoidHom.id ℕ).prod (AddMonoidHom.id ℕ)
  let e : ℕ →+ Unit := 0
  refine ⟨d, e, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ?_⟩
  rintro ⟨S, hS⟩
  have h : S 1 + 1 = 0 := (hS 1).2
  exact Nat.succ_ne_zero (S 1) h
