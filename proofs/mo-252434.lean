import OMAStatements.S_mo_252434

theorem OMA.solution : type_of% @OMA.S_mo_252434.main := by
  intro A _ _ _ _ a b h
  have comm : a * b - b * a = 1 := sub_eq_zero.mp h
  -- The Wintner–Wielandt identity follows from the product rule for commutators.
  have comm_pow (n : ℕ) :
      a * b ^ (n + 1) - b ^ (n + 1) * a = ((n + 1 : ℕ) : ℂ) • b ^ n := by
    induction n with
    | zero => simpa using comm
    | succ n ih =>
      rw [pow_succ b (n + 1)]
      calc
        a * (b ^ (n + 1) * b) - (b ^ (n + 1) * b) * a =
            (a * b ^ (n + 1) - b ^ (n + 1) * a) * b +
              b ^ (n + 1) * (a * b - b * a) := by noncomm_ring
        _ = ((n + 1 + 1 : ℕ) : ℂ) • b ^ (n + 1) := by
          rw [ih, comm, mul_one, smul_mul_assoc, ← pow_succ, Nat.cast_succ (n + 1),
            add_smul, one_smul]
  have bound (n : ℕ) : ((n : ℝ) + 1) * ‖b ^ n‖ ≤ (2 * ‖a‖ * ‖b‖) * ‖b ^ n‖ := by
    have pow_bound : ‖b ^ (n + 1)‖ ≤ ‖b ^ n‖ * ‖b‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    calc
      ((n : ℝ) + 1) * ‖b ^ n‖ = ‖((n + 1 : ℕ) : ℂ) • b ^ n‖ := by
        rw [norm_smul, Complex.norm_natCast, Nat.cast_succ]
      _ = ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖ := by rw [comm_pow]
      _ ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * ‖b ^ (n + 1)‖ + ‖b ^ (n + 1)‖ * ‖a‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (2 * ‖a‖) * ‖b ^ (n + 1)‖ := by ring
      _ ≤ (2 * ‖a‖) * (‖b ^ n‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left pow_bound (by positivity)
      _ = (2 * ‖a‖ * ‖b‖) * ‖b ^ n‖ := by ring
  have pow_ne_zero (n : ℕ) : b ^ n ≠ 0 := by
    induction n with
    | zero => simpa only [pow_zero] using (one_ne_zero : (1 : A) ≠ 0)
    | succ n ih =>
      intro hz
      have hsmul : ((n + 1 : ℕ) : ℂ) • b ^ n = 0 := by
        simpa only [hz, mul_zero, zero_mul, sub_self] using (comm_pow n).symm
      exact ih ((smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have hn' := le_of_mul_le_mul_right (bound n) (norm_pos_iff.mpr (pow_ne_zero n))
  linarith
