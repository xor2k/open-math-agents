import OMAStatements.S_mo_484780

namespace OMA.P_mo_484780

open OMA.S_mo_484780

private def digit (n : ℕ) : Fin 8 :=
  if n.Prime then 5 else 1

private noncomputable def code (n : ℕ) : ℝ :=
  Real.ofDigits (fun k => digit (k + n))

-- Multiplying by eight exposes the first digit as the integer part.
private lemma code_step (n : ℕ) :
    8 * code n = (digit n : ℕ) + code (n + 1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun k => digit (k + n)) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, Nat.cast_ofNat] at h
  have hs : (fun i : ℕ => digit (i + 1 + n)) = fun i => digit (i + (n + 1)) := by
    funext i
    congr 1
    omega
  rw [hs] at h
  change code n = ((digit n : ℕ) : ℝ) * (8 : ℝ)⁻¹ + (8 : ℝ)⁻¹ * code (n + 1) at h
  linear_combination 8 * h

private lemma code_scaled (n : ℕ) :
    ∃ m : ℕ, (8 : ℝ) ^ n * code 0 = (m : ℝ) + code n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨8 * m + (digit n : ℕ), ?_⟩
    rw [pow_succ', mul_assoc, hm, mul_add, code_step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

private lemma code_sine (n : ℕ) :
    Real.sin (2 * Real.pi * code n) ≤ 0 ↔ n.Prime := by
  have hstep := code_step n
  have hlo : 0 ≤ code (n + 1) := Real.ofDigits_nonneg _
  have hhi : code (n + 1) ≤ 1 := Real.ofDigits_le_one _
  have hperiod : 0 < 2 * Real.pi := by positivity
  by_cases hp : n.Prime
  · rw [digit, if_pos hp] at hstep
    change 8 * code n = 5 + code (n + 1) at hstep
    have hhalf : (1 / 2 : ℝ) < code n := by linarith
    have hone : code n < 1 := by linarith
    refine iff_of_true ?_ hp
    rw [← Real.sin_sub_two_pi]
    apply (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_).le
    · linarith [mul_lt_mul_of_pos_left hone hperiod]
    · linarith [mul_lt_mul_of_pos_left hhalf hperiod]
  · rw [digit, if_neg hp, Fin.val_one, Nat.cast_one] at hstep
    have hzero : 0 < code n := by linarith
    have hhalf : code n < (1 / 2 : ℝ) := by linarith
    refine iff_of_false ?_ hp
    exact not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi (mul_pos hperiod hzero)
      (by linarith [mul_lt_mul_of_pos_left hhalf hperiod]))

private lemma positivePart_eq_max (x : ℝ) : positivePart x = max x 0 := by
  rw [positivePart, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx]
    ring
  · rw [abs_of_nonpos hx, max_eq_right hx]
    ring

end OMA.P_mo_484780

open OMA.P_mo_484780 OMA.S_mo_484780 in
theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  refine ⟨code 0, ?_⟩
  intro z
  rw [primeZero, positivePart_eq_max, positivePart_eq_max,
    add_eq_zero_iff_of_nonneg (le_max_right _ _) (le_max_right _ _)]
  have hzcast : 0 ≤ (z : ℝ) ↔ 0 ≤ z := by norm_cast
  simp only [max_eq_right_iff, neg_nonpos, hzcast]
  rw [and_comm]
  refine and_congr_right fun hz => ?_
  have hz' : (z : ℝ) = (z.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hz).symm
  rw [hz', Real.rpow_natCast]
  obtain ⟨m, hm⟩ := code_scaled z.toNat
  rw [mul_assoc, hm, show 2 * Real.pi * ((m : ℝ) + code z.toNat) =
    2 * Real.pi * code z.toNat + m * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
  exact code_sine z.toNat
