import OMAStatements.S_mo_479063
import Mathlib
open Nat

theorem OMA.solution : type_of% @OMA.S_mo_479063.main := by
  set a : ℕ → ℕ → ℝ := fun n m => (1 / ((m : ℝ) + 1)) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) with ha
  have hf : Summable (fun n : ℕ => 1 / ((2 * (n + 1)).factorial : ℝ)) := by
    have := (Real.hasSum_cosh 1).summable
    have := (summable_nat_add_iff 1).mpr this
    simpa using this
  have hg : Summable (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [one_div_pow] using this
  have hU : Summable (Function.uncurry a) := by
    refine Summable.of_nonneg_of_le (fun x => by simp only [Function.uncurry, ha]; positivity) (fun x => ?_)
      (hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity))
    obtain ⟨n, m⟩ := x
    simp only [Function.uncurry, ha]
    rw [div_eq_mul_one_div, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    · have : (0:ℝ) ≤ 1 / ((m:ℝ) + 1) := by positivity
      have h1 : 1 / ((m:ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      exact pow_le_pow_of_le_one this h1 (by omega)
  have hrow : ∀ m : ℕ, ∑' n, a n m = Real.cosh (1 / ((m : ℝ) + 1)) - 1 := by
    intro m
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (1 / ((m : ℝ) + 1)))
    simp only [Finset.sum_range_one, mul_zero, pow_zero, factorial_zero, cast_one, div_one] at h
    exact h.tsum_eq
  have hz : ∀ n : ℕ, riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
      ((∑' m, a n m : ℝ) : ℂ) := by
    intro n
    rw [zeta_nat_eq_tsum_of_gt_one (by omega), Complex.ofReal_tsum]
    rw [tsum_eq_zero_add']
    · simp only [ha]
      push_cast
      rw [tsum_div_const]
      simp
    · refine Summable.of_norm ?_
      simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * (n + 1)))
      exact this
  calc _ = ∑' n, ((∑' m, a n m : ℝ) : ℂ) := tsum_congr hz
    _ = ((∑' n, ∑' m, a n m : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
    _ = _ := by
      congr 1
      rw [← hU.tsum_comm]
      exact tsum_congr hrow
