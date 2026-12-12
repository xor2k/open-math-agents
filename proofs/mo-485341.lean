import OMAStatements.S_mo_485341

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485341.main) := by
  rintro ⟨X, t, d, n, hd⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let U : Set (X → X) :=
    (fun f : X → X => f x) ⁻¹' ({x} : Set X) ∩
    (fun f : X → X => f y) ⁻¹' ({x} : Set X)
  have hopen : IsOpen U :=
    ((isOpen_discrete {x}).preimage (continuous_apply x)).inter
      ((isOpen_discrete {x}).preimage (continuous_apply y))
  have hne : U.Nonempty := ⟨fun _ => x, rfl, rfl⟩
  obtain ⟨f, hf, hfU⟩ := hd.exists_mem_open hopen hne
  change f x = x ∧ f y = x at hfU
  exact hxy (hf.1 (hfU.1.trans hfU.2.symm))
