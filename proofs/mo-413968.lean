import OMAStatements.S_mo_413968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  refine ⟨hφ.const_mul (Real.exp (-c / 2) : ℂ), ?_⟩
  intro z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_pow, ← mul_assoc]
  have hexp : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp, one_mul]
