import OMAStatements.S_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b hab
    have h1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      rcases lt_or_gt_of_ne hab with h | h
      · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
        rw [abs_of_pos (by linarith)]
        linarith
    linarith
  · intro a
    push_cast
    simp
