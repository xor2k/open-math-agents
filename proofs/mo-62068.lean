import OMAStatements.S_mo_62068

open OMA.S_mo_62068 (VarFun)

/-- The hull rule forces the interval of the additive identity to contain every interval,
since each element added to its inverse gives the identity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main) := by
  rintro ⟨add, hHull, G, _, hAdd⟩
  let _ : AddCommGroup VarFun := G
  obtain ⟨a, ha⟩ := exists_lt (0 : VarFun).a
  let u : VarFun :=
    { a := a
      b := (0 : VarFun).a
      hab := ha
      f := fun _ => 0
      hf := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩ }
  have hLeft := (hHull u (-u)).1
  rw [← hAdd u (-u), add_neg_cancel] at hLeft
  exact (not_le_of_gt ha) (hLeft.trans_le (min_le_left _ _))
