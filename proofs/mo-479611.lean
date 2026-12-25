import OMAStatements.S_mo_479611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479611.main := by
  intro G _ q v hv hq
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun a => ⟨fun h => ?_, fun h b => ?_⟩,
    fun b => ⟨fun h => ?_, fun h a => ?_⟩⟩
  · rw [add_mul, zpow_add]
  · rw [mul_add, zpow_add]
  · have h1 := h 1
    rw [hv, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_right hq.ne'
  · rw [hv, h, zero_mul, zero_mul]
  · have h1 := h 1
    rw [hv, one_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right hq.ne'
  · rw [hv, h, mul_zero, zero_mul]
