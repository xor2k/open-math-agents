import OMAStatements.S_oeis_a162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := by
  intro n ⟨_, w, hgw, _, _, hwr⟩
  have hw0 : 0 < w := Nat.zero_lt_of_lt hgw
  have hmul : w * w ≤ OMA.S_oeis_a162175.reducedPrime n :=
    (Nat.le_div_iff_mul_le hw0).mp hwr
  have hsq : ((w : ℝ)) ^ 2 ≤ (OMA.S_oeis_a162175.reducedPrime n : ℝ) := by
    exact_mod_cast (by simpa [sq] using hmul)
  have hsqrt : (w : ℝ) ≤ Real.sqrt (OMA.S_oeis_a162175.reducedPrime n : ℝ) :=
    Real.le_sqrt_of_sq_le hsq
  have hgw' : (OMA.S_oeis_a162175.primeGap n : ℝ) + 1 ≤ (w : ℝ) := by
    exact_mod_cast hgw
  linarith
