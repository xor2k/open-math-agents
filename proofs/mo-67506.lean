import OMAStatements.S_mo_67506
import Mathlib.Analysis.PSeries

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  let c := Real.pi / y ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hbase : Summable (fun j : ℕ => (2 / c ^ 2) * (1 / (j : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  have hf : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbase
    by_cases hj : j = 0
    · simp [hj]
    have hjp : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have hpow : c ^ 2 * (j : ℝ) ^ 4 / 2 ≤ Real.exp (c * (j : ℝ) ^ 2) := by
      rw [show c ^ 2 * (j : ℝ) ^ 4 = (c * (j : ℝ) ^ 2) ^ 2 by ring]
      simpa only [Nat.factorial_two, Nat.cast_ofNat] using
        Real.pow_div_factorial_le_exp (c * (j : ℝ) ^ 2) (by positivity) 2
    have hexp : Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2) ≤
        2 / (c ^ 2 * (j : ℝ) ^ 4) := by
      rw [show -Real.pi * (j : ℝ) ^ 2 / y ^ 2 = -(c * (j : ℝ) ^ 2) by unfold c; ring,
        Real.exp_neg]
      simpa only [inv_div] using inv_anti₀ (by positivity) hpow
    calc
      _ ≤ (j : ℝ) ^ 2 * (2 / (c ^ 2 * (j : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = (2 / c ^ 2) * (1 / (j : ℝ) ^ 2) := by field_simp
  refine ⟨hf, mul_pos (by positivity) (hf.tsum_pos (fun j => by positivity) 1 ?_)⟩
  positivity
