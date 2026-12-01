import OMAStatements.S_mo_245392

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, hG⟩
  obtain ⟨e⟩ := hG Unit Unit
  have h : (fun _ : Unit => (false, ())) = (fun _ : Unit => (true, ())) :=
    e.symm.injective (Subsingleton.elim _ _)
  exact Bool.false_ne_true (congrArg (fun f => (f ()).1) h)
