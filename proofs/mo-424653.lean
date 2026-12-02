import OMAStatements.S_mo_424653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have hz : ζ ≠ 0 := by rintro rfl; simp [zero_pow hn.ne'] at hζ
  have he : η ≠ 0 := by rintro rfl; simp [zero_pow hm.ne'] at hη
  refine ⟨?_, by field_simp, by field_simp⟩
  rw [mul_pow, mul_pow, hζ, hη]; simp
