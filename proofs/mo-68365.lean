import OMAStatements.S_mo_68365

open Polynomial OMA.S_mo_68365

/-- In dimension one, the vacuous preservation implication would force the
criterion even for the matrix with sole entry `C (-1)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68365.main) := by
  intro h
  let G : Matrix (Fin 1) (Fin 1) ℝ[X] := fun _ _ => C (-1)
  have hCriterion : Criterion G := (h.1 1 1 G).mp (by
    intro hm
    omega)
  have hCoeff := hCriterion.1 0 0 0
  change 0 ≤ (C (-1 : ℝ)).coeff 0 at hCoeff
  norm_num [coeff_C_zero] at hCoeff
