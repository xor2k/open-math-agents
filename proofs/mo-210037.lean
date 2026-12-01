import OMAStatements.S_mo_210037

open OMA.S_mo_210037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210037.main) := by
  rintro ⟨θ, hθ⟩
  obtain ⟨C, _, hbound⟩ := hθ 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have hY : (1 : ℝ) ≤ n := (le_max_right C 1).trans hn.le
  have hS : S 0 1 (n : ℝ) = (n : ℂ) := by
    simp [S, e]
  have hmajor : major 0 1 0 1 (n : ℝ) = 0 := by
    simp [major]
  have h := hbound 1 (n : ℝ) le_rfl hY 0 1 Nat.zero_lt_one (by simp) 0
  have hle : (n : ℝ) ≤ C := by
    simpa [hS, hmajor, Complex.norm_natCast, Real.one_rpow] using h
  exact ((le_max_left C 1).trans_lt hn).not_ge hle
