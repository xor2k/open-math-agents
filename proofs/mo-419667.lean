import OMAStatements.S_mo_419667
import Mathlib

open OMA.S_mo_419667

lemma oma_sq_eq_zero (u : ℝ) (hu2 : u ^ 2 = 0) : u = 0 := by
  rcases lt_trichotomy u 0 with h | h | h
  · exfalso
    nlinarith
  · exact h
  · exfalso
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have hs4 : Real.sqrt 4 = 2 := by
    have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h20 : (0 : ℝ) ≤ 2 := by norm_num
    rw [h42]
    exact Real.sqrt_sq h20
  have hm1 : (1 : ℝ) * 1 = 1 := by norm_num
  have hm4 : (4 : ℝ) * 2 = 8 := by norm_num
  rw [Real.sqrt_one, hm1, div_one] at h1
  rw [hs4, hm4] at h4
  have hu2 : u ^ 2 = 0 := by
    apply le_antisymm <;> linarith
  have hv : v = -1 := by
    apply le_antisymm <;> linarith
  exact And.intro (oma_sq_eq_zero u hu2) hv
