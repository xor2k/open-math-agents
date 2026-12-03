import OMAStatements.S_mo_76592
import Mathlib

lemma one_sub_abs_le_cos (θ : ℝ) : 1 - |θ| ≤ Real.cos θ := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h2 : Real.sin (θ / 2) ^ 2 ≤ |Real.sin (θ / 2)| := by
    have hs : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
    nlinarith [sq_abs (Real.sin (θ / 2)), abs_nonneg (Real.sin (θ / 2))]
  have h3 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h4 : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_two]
    ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hre : (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re ≤
      ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ :=
    Complex.re_le_norm _
  have hsum : (S.card : ℝ) - ∑ i ∈ S, |θ i| ≤
      (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re := by
    rw [Complex.re_sum]
    have hcard : (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hcos : (Complex.exp (Complex.I * ↑(θ i))).re = Real.cos (θ i) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [hcos]
    exact one_sub_abs_le_cos (θ i)
  exact hsum.trans hre
