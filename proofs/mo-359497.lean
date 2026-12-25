import OMAStatements.S_mo_359497
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_mo_359497.main := by
  intro a F C k s ha0 hC hk hs hF
  have hsum : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
    have h1 : Summable (fun n : ℕ => C * (n : ℝ) ^ (k - s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : k - s.re ≠ 0 := by linarith
      simp [ha0, Real.zero_rpow this]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.rpow_sub hn', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hC n) (by positivity)
  have hS : Summable (fun n : ℕ => a n / (n : ℂ) ^ s) := by
    refine Summable.of_norm (hsum.congr (fun n => ?_))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    · rw [norm_div, Complex.norm_natCast_cpow_of_pos hn]
  refine ⟨hS, ?_⟩
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have key := hasSum_mellin (a := a) (p := fun n : ℕ => 2 * π * n) (F := F) (s := s)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl ha0
      · right
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        positivity)
    (by linarith)
    (fun t ht => by
      refine (hF t ht).congr_fun ?_ <;> intro n <;> simp)
    (by
      refine (hsum.mul_left ((2 * π) ^ s.re)⁻¹).congr (fun n => ?_)
      rw [Real.mul_rpow h2pi.le (Nat.cast_nonneg n)]
      simp only [div_eq_mul_inv, mul_inv]
      ring)
  rw [← key.tsum_eq, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have e : ((2 * π * n : ℝ) : ℂ) ^ s = (2 * π : ℂ) ^ s * (n : ℂ) ^ s := by
    have := Complex.mul_cpow_ofReal_nonneg h2pi.le (Nat.cast_nonneg n) s
    push_cast at this ⊢
    exact this
  rw [e, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring
