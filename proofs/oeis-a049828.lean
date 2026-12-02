import OMAStatements.S_oeis_a049828

open OMA.S_oeis_a049828

/-- On the diagonal, the first remainder is zero and the algorithm stops. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  have stop (f a : ℕ) : euclAux f a 0 = 0 := by
    cases f <;> simp [euclAux]
  intro n
  cases n with
  | zero => rfl
  | succ n => simp [eucl, euclAux, stop]
