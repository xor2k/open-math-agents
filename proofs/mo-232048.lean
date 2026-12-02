import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, h⟩
  have h2 : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h2
  have h3 := congrArg PowerSeries.order h2
  rw [PowerSeries.order_pow, PowerSeries.order_pow, PowerSeries.order_X] at h3
  obtain ⟨k, hk⟩ : ∃ k : ℕ, PowerSeries.order y = k := by
    cases h : PowerSeries.order y with
    | top => exact absurd (PowerSeries.order_eq_top.mp h) hy
    | coe k => exact ⟨k, rfl⟩
  rw [hk] at h3
  simp only [nsmul_eq_mul] at h3
  have : (2 : ℕ) = 3 * k := by exact_mod_cast h3
  omega
