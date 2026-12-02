import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  intro h
  obtain ⟨μ, hμ⟩ := h
  have key : ∀ x : ℝ, 0 ≤ x → ∫ y in Ioi (0:ℝ), Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      = Real.exp (-x^2/2) * ∫ y in Ioi (0:ℝ), Real.exp (-(x*y) - y^2) := by
    intro x hx
    rw [← integral_const_mul]
    congr 1; ext y
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hint : ∀ x : ℝ, 0 ≤ x → IntegrableOn (fun y : ℝ => Real.exp (-(x*y) - y^2)) (Ioi 0) := by
    intro x hx
    have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y^2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    refine Integrable.mono' (h0.integrableOn) ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(x*y) - y^2)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have : 0 ≤ x * y := mul_nonneg hx (le_of_lt hy)
      linarith
  have e0 := hμ 0 le_rfl
  have e1 := hμ 1 zero_le_one
  rw [key 0 le_rfl] at e0
  rw [key 1 zero_le_one] at e1
  have hpos : 0 < Real.exp (-(1:ℝ)^2/2) := Real.exp_pos _
  have h0 : Real.exp (-(0:ℝ)^2/2) = 1 := by simp
  rw [h0] at e0
  have e1' : ∫ y in Ioi (0:ℝ), Real.exp (-(1*y) - y^2) = μ := by
    apply mul_left_cancel₀ hpos.ne'
    rw [e1]; ring
  have hD : 0 < ∫ y in Ioi (0:ℝ), (Real.exp (-(0*y) - y^2) - Real.exp (-(1*y) - y^2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun y : ℝ => Real.exp (-(0*y) - y^2) - Real.exp (-(1*y) - y^2)) ∩ Ioi 0 = Ioi 0 := by
        ext y
        simp only [Function.mem_support, mem_inter_iff, mem_Ioi, and_iff_right_iff_imp]
        intro hy
        have : Real.exp (-(1*y) - y^2) < Real.exp (-(0*y) - y^2) := Real.exp_lt_exp.2 (by linarith)
        linarith
      rw [this]; simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      have : Real.exp (-(1*y) - y^2) ≤ Real.exp (-(0*y) - y^2) := Real.exp_le_exp.2 (by have : (0:ℝ) < y := hy; linarith)
      simp only [Pi.zero_apply]; linarith
    · exact (hint 0 le_rfl).sub (hint 1 zero_le_one)
  rw [integral_sub (hint 0 le_rfl) (hint 1 zero_le_one)] at hD
  linarith
