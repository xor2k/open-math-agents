import OMAStatements.S_mo_438471

open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A h
    have d₀ := congrArg (fun M : Mat => M 0 0) h
    have d₁ := congrArg (fun M : Mat => M 1 1) h
    have a₁₀ := congrArg (fun M : Mat => M 0 1) h
    change A 0 0 = -A 0 0 at d₀
    change A 1 1 = -A 1 1 at d₁
    change A 1 0 = -A 0 1 at a₁₀
    have a₀₀ : A 0 0 = 0 := by linarith
    have a₁₁ : A 1 1 = 0 := by linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.smul_apply, smul_eq_mul, a₀₀, a₁₁, a₁₀]
    · rw [Matrix.det_fin_two, a₀₀, a₁₁, a₁₀]
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩
