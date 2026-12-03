import OMAStatements.S_mo_255268
import Mathlib

open Real MeasureTheory

private lemma cos_pow_four_eq (t : ℝ) :
    (cos t) ^ 4 = 3 / 8 + 1 / 2 * cos (2 * t) + 1 / 8 * cos (4 * t) := by
  have h1 : cos (2 * t) = 2 * (cos t) ^ 2 - 1 := by
    rw [two_mul, cos_add, ← sq, ← sq, sin_sq]
    ring
  have h2 : cos (4 * t) = 2 * (cos (2 * t)) ^ 2 - 1 := by
    have : 4 * t = 2 * (2 * t) := by ring
    rw [this, two_mul, cos_add, ← sq, ← sq, sin_sq]
    ring
  linarith [sq_nonneg (cos t), show (cos t) ^ 4 = ((cos t) ^ 2) ^ 2 by ring,
    show (cos (2 * t)) ^ 2 = (2 * (cos t) ^ 2 - 1) ^ 2 by rw [h1]]

private lemma hasDerivAt_antideriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => 3 / 8 * x + 1 / 4 * sin (2 * x) + 1 / 32 * sin (4 * x))
      ((cos t) ^ 4) t := by
  have hd1 : HasDerivAt (fun x : ℝ => 3 / 8 * x) (3 / 8) t := by
    have := (hasDerivAt_id t).const_mul (3 / 8)
    simpa only [mul_one, id_eq] using this
  have hd2 : HasDerivAt (fun x : ℝ => 1 / 4 * sin (2 * x)) (1 / 4 * (cos (2 * t) * 2)) t := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      have := (hasDerivAt_id t).const_mul 2
      simpa only [mul_one, id_eq] using this
    exact ((hasDerivAt_sin (2 * t)).comp t h2).const_mul (1 / 4)
  have hd3 : HasDerivAt (fun x : ℝ => 1 / 32 * sin (4 * x)) (1 / 32 * (cos (4 * t) * 4)) t := by
    have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
      have := (hasDerivAt_id t).const_mul 4
      simpa only [mul_one, id_eq] using this
    exact ((hasDerivAt_sin (4 * t)).comp t h4).const_mul (1 / 32)
  have hval : 3 / 8 + 1 / 4 * (cos (2 * t) * 2) + 1 / 32 * (cos (4 * t) * 4) = (cos t) ^ 4 := by
    rw [cos_pow_four_eq]
    ring
  rw [← hval]
  exact (hd1.add hd2).add hd3

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hint : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
    have hcont : Continuous (fun t : ℝ => (cos t) ^ 4) := continuous_cos.pow 4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_antideriv t)
      (hcont.intervalIntegrable 0 (2 * π))]
    simp only [mul_zero, sin_zero, add_zero, sub_zero]
    have h4 : sin (2 * (2 * π)) = 0 := by
      simpa [show (2 : ℝ) * (2 * π) = ((4 : ℕ) : ℝ) * π by push_cast; ring] using sin_nat_mul_pi 4
    have h8 : sin (4 * (2 * π)) = 0 := by
      simpa [show (4 : ℝ) * (2 * π) = ((8 : ℕ) : ℝ) * π by push_cast; ring] using sin_nat_mul_pi 8
    rw [h4, h8]
    ring
  refine ⟨hint, ?_⟩
  intro C hC
  rw [hint] at hC
  nlinarith [Real.pi_pos]
