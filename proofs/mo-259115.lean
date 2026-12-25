import OMAStatements.S_mo_259115

theorem OMA.solution : type_of% @OMA.S_mo_259115.main := by
  intro k
  have hn : ((k : ℝ) + 2) > 0 := by positivity
  have hcast : (((k + 2 : ℕ) : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
  -- sum of cosines over a full period vanishes
  have hcos : ∑ j ∈ Finset.range (k + 2), Real.cos (2 * (Real.pi * (j : ℝ) / ((k : ℝ) + 2))) = 0 := by
    have hz := (Complex.isPrimitiveRoot_exp (k + 2) (by omega)).geom_sum_eq_zero
      (by omega : 1 < k + 2)
    have h := congrArg Complex.re hz
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.exp_nat_mul]
    have e : (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((k + 2 : ℕ) : ℂ))
        = ((2 * (Real.pi * (j : ℝ) / ((k : ℝ) + 2)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  have hsin : ∑ j ∈ Finset.range (k + 2), Real.sin (Real.pi * (j : ℝ) / ((k : ℝ) + 2)) ^ 2
      = ((k : ℝ) + 2) / 2 := by
    have : ∀ j ∈ Finset.range (k + 2), Real.sin (Real.pi * (j : ℝ) / ((k : ℝ) + 2)) ^ 2
        = 1 / 2 - Real.cos (2 * (Real.pi * (j : ℝ) / ((k : ℝ) + 2))) / 2 :=
      fun j _ => Real.sin_sq_eq_half_sub _
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hcos]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcast]
    ring
  have hsin' : ∑ j ∈ Finset.range (k + 1),
      Real.sin (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 = ((k : ℝ) + 2) / 2 := by
    rw [Finset.sum_range_succ'] at hsin
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero] at hsin
    linarith
  have hs : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set s := Real.sin (Real.pi / ((k : ℝ) + 2)) with hsdef
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (Real.sin (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2)) / s) ^ 2
      = (((k : ℝ) + 2) / 2) / s ^ 2 := by
    simp only [div_pow]
    rw [← Finset.sum_div, hsin']
  rw [hsum]
  have e1 : (((k : ℝ) + 2) / 2) / s ^ 2 = (s * Real.sqrt (2 / ((k : ℝ) + 2)))⁻¹ ^ 2 := by
    rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [e1, Real.sqrt_sq (by positivity), one_div, inv_inv, mul_comm]
