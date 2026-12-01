import OMAStatements.S_mo_461229

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_461229.main := by
  intro k hk
  have hpos : 0 < 2 * k ^ 2 := by positivity
  have hcov (s t : ℝ) :
      (∫ r in Set.Iic s, Real.exp (-(k ^ 2) * (t - r)) *
        Real.exp (-(k ^ 2) * (s - r))) =
        Real.exp (-(k ^ 2) * (t - s)) / (2 * k ^ 2) := by
    have hfactor :
        (fun r : ℝ => Real.exp (-(k ^ 2) * (t - r)) *
          Real.exp (-(k ^ 2) * (s - r))) =
        fun r => Real.exp (-(k ^ 2) * (t + s)) * Real.exp ((2 * k ^ 2) * r) := by
      funext r
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hfactor, integral_const_mul, integral_exp_mul_Iic hpos, ← mul_div_assoc,
      ← Real.exp_add]
    congr 2
    ring
  refine ⟨?_, ?_, fun s t _ => hcov s t, ?_⟩
  · intro t
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(k ^ 2))).exp
  · intro x
    have h := (hasDerivAt_id x).const_mul k
    constructor
    · simpa [neg_mul, mul_comm] using h.cos
    · have hcoeff : -k * (Real.cos (k * x) * k) = -(k ^ 2) * Real.cos (k * x) := by
        ring
      simpa [hcoeff] using h.sin.const_mul (-k)
  · calc
      _ = Real.exp (-(k ^ 2) * (1 / k ^ 2 - 0)) / (2 * k ^ 2) := hcov 0 (1 / k ^ 2)
      _ = Real.exp (-1) / (2 * k ^ 2) := by
        congr 2
        rw [sub_zero]
        field_simp
