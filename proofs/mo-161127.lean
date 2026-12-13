import OMAStatements.S_mo_161127
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Real

theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  intro r rp rpp kg K
  have hr (x : ℝ) : 1 ≤ r x := by
    dsimp [r]
    linarith [Real.neg_one_le_cos x]
  have hp (x : ℝ) : 0 < r x := lt_of_lt_of_le zero_lt_one (hr x)
  refine ⟨hr, by simp [kg, rp], by simp [kg, rp], ?_, ?_, ?_⟩
  · intro x hx h
    simp only [K, rpp, neg_neg]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩)
      (mul_pos (hp x) (by positivity))
  · intro x hx h
    simp only [K, rpp, neg_neg]
    exact div_neg_of_neg_of_pos
      (Real.cos_neg_of_pi_div_two_lt_of_lt hx (by linarith [Real.pi_pos]))
      (mul_pos (hp x) (by positivity))
  · let f : ℝ → ℝ := fun x => K x * (2 * π * r x * Real.sqrt (1 + (rp x) ^ 2))
    have hf (x : ℝ) : f x =
        Real.cos x / (1 + (-Real.sin x) ^ 2) ^ 2 *
          (2 * π * Real.sqrt (1 + (-Real.sin x) ^ 2)) := by
      simp only [f, K, rpp, rp, neg_neg]
      have hx := hp x
      field_simp
    have hs (x : ℝ) : f (π - x) = -f x := by
      rw [hf, hf, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, neg_mul]
    have hi := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
    simp only [hs, sub_self, sub_zero, intervalIntegral.integral_neg] at hi
    change (∫ x in (0 : ℝ)..π, f x) = 0
    linarith
