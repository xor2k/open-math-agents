import OMAStatements.S_mo_179309

open scoped BigOperators

/-- Give message zero mass `1 - ε` and divide `ε` equally among the other messages.
A pointwise upper bound on conditional errors also bounds their uniform mean. -/
theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  constructor
  · intro n ε hε hε_one
    have hcount : 0 < (n + 1 : ℝ) := by positivity
    let μ : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 - ε else ε / (n + 1 : ℝ)
    have htail : (∑ _ : Fin (n + 1), ε / (n + 1 : ℝ)) = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ ε hcount.ne'
    refine ⟨μ, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · simpa [μ, hi] using sub_pos.mpr hε_one
      · simpa [μ, hi] using div_pos hε hcount
    · rw [Fin.sum_univ_succ]
      simp only [μ, if_pos rfl, Fin.succ_ne_zero, if_false, htail, sub_add_cancel]
    · rw [Fin.sum_univ_succ]
      simp only [μ, if_pos rfl, if_true, Fin.succ_ne_zero, if_false, zero_add, htail, le_rfl]
  · intro n err ε herr
    have hcount : 0 < (n + 1 : ℝ) := by positivity
    -- adapted from `FiniteProbabilityWeights.mean_mono` in proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.R2.H1.R1.H1.lean
    calc
      (∑ i, err i) / (n + 1 : ℝ) ≤ (∑ _ : Fin (n + 1), ε) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => herr i) hcount.le
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        rw [mul_comm, mul_div_cancel_right₀ ε hcount.ne']
