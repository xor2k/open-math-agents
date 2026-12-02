import OMAStatements.S_mo_198982

open OMA.S_mo_198982

/-- After `n` steps, cell `n` is ON and all cells to its right are OFF. -/
private theorem rightmost_on (n : ℕ) :
    (rule90^[n] single) (n : ℤ) = true ∧
      ∀ i : ℤ, (n : ℤ) < i → (rule90^[n] single) i = false := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_⟩
      intro i hi
      have hne : i ≠ 0 := by omega
      simp [single, hne]
  | succ n ih =>
      obtain ⟨on, off⟩ := ih
      simp only [Function.iterate_succ_apply', rule90]
      constructor
      · rw [show (↑(n + 1) : ℤ) - 1 = (n : ℤ) by omega,
          on, off _ (by omega)]
        rfl
      · intro i hi
        rw [off (i - 1) (by omega), off (i + 1) (by omega)]
        rfl

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have hzero : n = 0 := by simpa [h, single] using (rightmost_on n).1
  omega
