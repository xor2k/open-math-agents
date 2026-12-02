import OMAStatements.S_mo_291645

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba hright hleft
  have haa : a * a * c = a := by
    calc
      a * a * c = (a * (a + b)) * c := by rw [mul_add, hab, add_zero]
      _ = a := by rw [mul_assoc, hright, mul_one]
  calc
    a * c * a = a * c * (a * a * c) := congrArg (fun x => a * c * x) haa.symm
    _ = a * c * (((a + b) * a) * c) := by rw [add_mul, hba, add_zero]
    _ = a * ((c * (a + b)) * (a * c)) := by simp only [mul_assoc]
    _ = a := by rw [hleft, one_mul, ← mul_assoc, haa]
