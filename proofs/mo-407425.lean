import OMAStatements.S_mo_407425

open OMA.S_mo_407425

private theorem pathWeight_eq_pow {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ)
    (t : ℕ) (i j : Letter n) : pathWeight P t i j = (P ^ t) i j := by
  induction t generalizing i j with
  | zero => rw [pathWeight, pow_zero, Matrix.one_apply]
  | succ t ih => simp only [pathWeight, pow_succ' P t, Matrix.mul_apply, ih]

private theorem afterObservation_eq_matrixObservations {n : ℕ}
    (P : Matrix (Letter n) (Letter n) ℝ) (last : Letter n → ℝ)
    (i : Letter n) (rest : List (ℕ × Letter n)) :
    afterObservation P last i rest = matrixObservations P last i rest := by
  induction rest generalizing i with
  | nil => rfl
  | cons obs rest ih =>
    obtain ⟨t, j⟩ := obs
    simp only [afterObservation, matrixObservations, pathWeight_eq_pow, ih]

theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  constructor
  · simp only [pathWeight_eq_pow, afterObservation_eq_matrixObservations]
  · intro _ hτ
    simp only [pathWeight_eq_pow] at hτ ⊢
    exact mul_div_mul_right _ _ hτ.ne'
