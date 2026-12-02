import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2
import Mathlib

/-!
Since `3 ^ (Nat.log 3 n) ≤ n` and `log 3 > 1`, we have `Nat.log 3 n ≤ log n`, hence
`(Nat.log 3 n)^C ≤ ⌈(log n)^C⌉`; absence of cliques and independent sets of a size
implies absence for every larger size.
-/

open Filter Real ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2.H1 := by
  rintro ⟨C, hC, adj, hadj, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hadj, ?_⟩
  filter_upwards [hev] with n hn
  have hle : Nat.log 3 n ^ C ≤ ⌈(Real.log n) ^ (C : ℝ)⌉₊ := by
    have h1 : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have h3 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn0.ne'
        have h4 : ((3 : ℝ)) ^ Nat.log 3 n ≤ n := by exact_mod_cast h3
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_pow] at h5
        have h6 : (1 : ℝ) < Real.log 3 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have := Real.exp_one_lt_d9
          linarith
        have h7 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
        nlinarith
    have h2 : ((Nat.log 3 n : ℕ) : ℝ) ^ C ≤ (Real.log n) ^ (C : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 C
    have h3 : (((Nat.log 3 n ^ C : ℕ)) : ℝ) ≤ ⌈(Real.log n) ^ (C : ℝ)⌉₊ := by
      push_cast
      exact h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  exact ⟨hn.1.mono hle, hn.2.mono hle⟩
