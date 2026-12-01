import OMAStatements.S_oeis_a096010

open OMA.S_oeis_a096010

/-- For `A = 2` and `B = 4`, the first step from `4` lands at the smaller start `2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096010.main) := by
  intro h
  have hnew : newCycle (step 2 4) 4 := (h 1 1 (by decide)).1
  obtain ⟨_, x, k, p, hp, hperiod, hreach, hminimal⟩ := hnew
  -- Appending one period ensures the path to the same point has positive length.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, p + k = j + 1 := ⟨p + k - 1, by omega⟩
  have hstep : step 2 4 4 = 2 := by decide
  apply hminimal 2 (by decide) (by decide) j
  calc
    (step 2 4)^[j] 2 = (step 2 4)^[j + 1] 4 := by
      rw [Function.iterate_succ_apply, hstep]
    _ = x := by rw [← hj, Function.iterate_add_apply, hreach, hperiod]
