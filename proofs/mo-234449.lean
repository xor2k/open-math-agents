import OMAStatements.S_mo_234449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  dsimp only
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hv1 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2 * t) := by
    rw [Real.sqrt_sq (by positivity)]
  have hv2 : Real.sqrt ((Real.sqrt ((1 - t) / t)) ^ 2) = Real.sqrt ((1 - t) / t) := by
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hv3 : Real.sqrt ((2 * (1 - t)) ^ 2) = 2 * (1 - t) := by
    rw [Real.sqrt_sq (by positivity)]
  have hsq_tt : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht0.le
  have hsq_1t : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have hdiv_t : Real.sqrt (t / t) = 1 := by
    rw [div_self ht0.ne', Real.sqrt_one]
  have hdiv_1t : Real.sqrt ((1 - t) / (1 - t)) = 1 := by
    rw [div_self h1t.ne', Real.sqrt_one]
  have hmul_2 : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) := by
      field_simp
    rw [h, hsq_1t]
  have hsq_2 : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [hv1, hsq_tt, hdiv_t]
    have hd : 1 + 1 * (1 / (2 * t)) ≠ 0 := by positivity
    field_simp
    ring
  · rw [hv2, hmul_2, hsq_2]
    have hd : 1 + (1 - t) / t ≠ 0 := by positivity
    field_simp
    ring
  · rw [hv3, hsq_1t, hdiv_1t]
    have hd : 1 + 1 * (2 * (1 - t)) ≠ 0 := by
      linarith
    field_simp
    ring
