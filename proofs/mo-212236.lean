import OMAStatements.S_mo_212236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl x
    simpa using this
  have h := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  have e : (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 := by simp
  rw [e, h0] at h
  simp only [smul_eq_mul] at h
  have := hn x
  have := hn (-x)
  linarith
