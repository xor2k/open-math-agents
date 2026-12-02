import OMAStatements.S_mo_360638

open OMA.S_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha0 ha1
  have hbound : ∀ n : ℕ, |orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      simp only [orbit, step]
      split_ifs
      · simpa using mul_nonneg (pow_nonneg ha0.le _) (abs_nonneg x)
      · calc
          |a * orbit a x n| = a * |orbit a x n| := by rw [abs_mul, abs_of_pos ha0]
          _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha0.le
          _ = a ^ (n + 1) * |x| := by ring
  refine ⟨hbound, ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const |x|
