import OMAStatements.S_mo_124417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples (1:ℚ), AddSubgroup.mem_zmultiples _, ?_⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h : (2:ℚ) * n = 1 := by rw [hn]; norm_num
  have : (2:ℤ) * n = 1 := by exact_mod_cast h
  omega
