import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hnonneg hanti n
  have h1 : s n * ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range (n + 1), s k := by
    calc
      s n * ((n : ℝ) + 1) = ∑ _k ∈ Finset.range (n + 1), s n := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range (n + 1), s k := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h2 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum (Finset.range (n + 1)) fun k _ => hnonneg k
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (le_div_iff₀ hpos).mpr (h1.trans h2)
