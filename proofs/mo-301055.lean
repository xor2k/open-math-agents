import OMAStatements.S_mo_301055

open OMA.S_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hcard x hx
  obtain ⟨a, rfl⟩ := hx
  have hexp : 2 * (k + 1) * 2 = Fintype.card K + 1 := by
    omega
  calc
    (((a ^ 2) ^ (k + 1)) ^ 2) = (a ^ (2 * (k + 1))) ^ 2 :=
      congrArg (fun z : K => z ^ 2) (pow_mul a 2 (k + 1)).symm
    _ = a ^ (2 * (k + 1) * 2) := (pow_mul a (2 * (k + 1)) 2).symm
    _ = a ^ (Fintype.card K + 1) := by rw [hexp]
    _ = a ^ Fintype.card K * a := pow_succ a (Fintype.card K)
    _ = a * a := by rw [FiniteField.pow_card]
    _ = a ^ 2 := (pow_two a).symm
