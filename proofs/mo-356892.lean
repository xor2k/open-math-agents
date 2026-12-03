import OMAStatements.S_mo_356892

open OMA.S_mo_356892

private theorem factor_pos (b : Bool) : 0 < factor b := by
  cases b <;> norm_num [factor]

private theorem factor_le_half (b : Bool) : factor b ≤ 1 / 2 := by
  cases b <;> norm_num [factor]

private theorem run_bounds (choose : ℕ → Bool) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (n : ℕ) : 0 ≤ run choose r n ∧ run choose r n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
      simpa only [run, pow_zero] using And.intro hr₀ hr₁
  | succ n ih =>
      rw [run, pow_succ']
      refine ⟨mul_nonneg (factor_pos _).le ih.1, ?_⟩
      calc
        factor (choose n) * run choose r n ≤ (1 / 2 : ℝ) * run choose r n :=
          mul_le_mul_of_nonneg_right (factor_le_half _) ih.1
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hb := run_bounds choose r hr.1 hr.2
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ⟨(hb n).1, (hb n).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  · exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · intro hr_pos n
    induction n with
    | zero => exact hr_pos
    | succ n ih =>
        rw [run]
        exact mul_pos (factor_pos _) ih
