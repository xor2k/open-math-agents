import OMAStatements.S_mo_449320

open OMA.S_mo_449320
open Filter

/-- The cancellation for equal matrices in the MathOverflow question extends to
positive scalar multiples and makes the normalized trace equal to the scalar. -/
theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  let c (n : ℕ) : ℝ := if Even n then 1 else 2
  have hc (n : ℕ) : 0 < c n := by
    unfold c
    split <;> norm_num
  refine ⟨fun n => c n • (1 : Matrix (Cols n) (Cols n) ℝ), fun _ => 1, ?_, ?_, ?_⟩
  · intro n
    refine ⟨Matrix.PosDef.one.smul (hc n), Matrix.PosDef.one, ?_⟩
    intro i j hij
    simp [Matrix.smul_apply, Matrix.one_apply_ne hij]
  · intro n F hF
    change statistic (c n • (1 : Matrix (Cols n) (Cols n) ℝ)) 1 F = c n
    have hdim : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [statistic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ hF, Matrix.trace_smul, Matrix.trace_one, Rows,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul]
    exact mul_div_cancel_right₀ _ hdim
  · rintro ⟨l, hl⟩
    change Tendsto c atTop (nhds l) at hl
    have h₁ : l = 1 := tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds
      (Nat.frequently_even.mono fun n hn => if_pos hn)
    have h₂ : l = 2 := tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds
      (Nat.frequently_odd.mono fun n hn => if_neg (Nat.not_even_iff_odd.mpr hn))
    exact (by norm_num : (1 : ℝ) ≠ 2) (h₁.symm.trans h₂)
