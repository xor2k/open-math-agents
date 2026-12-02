import OMAStatements.S_mo_228478
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  refine ⟨(1, 0), (1/2, 6/5), (49/100 * 1 + 49/100 * (1/2), 49/100 * 0 + 49/100 * (6/5)), 49/100, 49/100, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_228478.LLLReduced OMA.S_mo_228478.dot
    simp
    norm_num [abs_of_pos]
  · simp
  · have f1 : ⌊(49/100:ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    have n1 : OMA.S_mo_228478.nrm (1, 0) = 1 := by
      simp [OMA.S_mo_228478.nrm, OMA.S_mo_228478.dot]
    have n2 : OMA.S_mo_228478.nrm (1/2, 6/5) = 13/10 := by
      unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [f1, n1, n2]
    have hm : max (1:ℝ) (13/10) = 13/10 := by norm_num
    rw [hm]
    unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
    apply Real.lt_sqrt_of_sq_lt
    have : (1/2 * Real.sqrt 2 * (13/10))^2 = 169/200 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]
    simp
    norm_num
  · have f1 : round (49/100:ℝ) = 0 := by rw [round_eq, Int.floor_eq_iff]; norm_num
    have n1 : OMA.S_mo_228478.nrm (1, 0) = 1 := by
      simp [OMA.S_mo_228478.nrm, OMA.S_mo_228478.dot]
    have n2 : OMA.S_mo_228478.nrm (1/2, 6/5) = 13/10 := by
      unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [f1, n1, n2]
    have hm : max (1:ℝ) (13/10) = 13/10 := by norm_num
    rw [hm]
    unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
    apply Real.lt_sqrt_of_sq_lt
    have : (1/2 * Real.sqrt 2 * (13/10))^2 = 169/200 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]
    simp
    norm_num
