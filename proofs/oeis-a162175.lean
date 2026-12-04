import OMAStatements.S_oeis_a162175

open OMA.S_oeis_a162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n hn
  rcases hn with ⟨_, w, hgap, hdvd, _, hlevel⟩
  have hw_sq : w * w ≤ reducedPrime n := by
    calc
      w * w ≤ w * (reducedPrime n / w) := Nat.mul_le_mul_left w hlevel
      _ = reducedPrime n := Nat.mul_div_cancel' hdvd
  have hw_sq_real : (w : ℝ) * (w : ℝ) ≤ (reducedPrime n : ℝ) := by
    exact_mod_cast hw_sq
  have hm : 0 ≤ (reducedPrime n : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt (reducedPrime n : ℝ) := Real.sqrt_nonneg _
  have hw : (w : ℝ) ≤ Real.sqrt (reducedPrime n : ℝ) := by
    by_contra! hlt
    have hsum : 0 < (w : ℝ) + Real.sqrt (reducedPrime n : ℝ) :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_lt hs hlt) hs
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    nlinarith only [hw_sq_real, Real.sq_sqrt hm, hprod]
  have hstep : primeGap n + 1 ≤ w := Nat.succ_le_of_lt hgap
  have hstep_real : (primeGap n : ℝ) + 1 ≤ (w : ℝ) := by
    exact_mod_cast hstep
  linarith only [hstep_real, hw]
