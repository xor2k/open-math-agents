import OMAStatements.S_mo_369262

open OMA.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    norm_num <;> positivity
  · norm_num
  · intro n
    have hderiv (z : ℝ) : deriv (fun u : ℝ => 2 * u ^ 2) z = 4 * z := by
      convert ((hasDerivAt_pow 2 z).const_mul (2 : ℝ)).deriv using 1 <;>
        norm_num <;> ring
    rw [hderiv, pow_succ (-3 : ℝ) n]
    ring
  · intro C hC
    have hg (n : ℕ) : (n : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith only [ih, hn]
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    refine ⟨n, ?_⟩
    have hs : C < Real.sqrt ((n : ℝ) + 1) := by
      apply Real.lt_sqrt_of_sq_lt
      linarith only [hn]
    have hbound : C * Real.sqrt ((n : ℝ) + 1) < |(-3 : ℝ) ^ n| := by
      calc
        C * Real.sqrt ((n : ℝ) + 1) <
            Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hs (hC.trans hs)
        _ = (n : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
        _ ≤ |(-3 : ℝ) ^ n| := by
          rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          exact hg n
    simpa only [Nat.cast_add, Nat.cast_one] using hbound
