import OMAStatements.S_arxiv_2010_06898
import Mathlib

open OMA.S_arxiv_2010_06898

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d had hc hdisc x
  set s := Real.sqrt ((d - a) ^ 2 + 4 * b * c)
  have hs : s ^ 2 = (d - a) ^ 2 + 4 * b * c := Real.sq_sqrt (le_of_lt hdisc)
  have h2c : 2 * c ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h2 | hc0
    · linarith
    · exact hc hc0
  constructor
  · rintro ⟨hcd, hfix⟩
    rw [div_eq_iff hcd] at hfix
    have hfac : (2 * c * x - (a - d + s)) * (2 * c * x - (a - d - s)) = 0 := by
      linear_combination -4 * c * hfix - hs
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      rw [eq_div_iff h2c]
      linear_combination h1
    · right
      rw [eq_div_iff h2c]
      linear_combination h2
  · intro hx_or
    have hfac : (2 * c * x - (a - d + s)) * (2 * c * x - (a - d - s)) = 0 := by
      rcases hx_or with hx | hx
      · rw [eq_div_iff h2c] at hx
        linear_combination (2 * c * x - (a - d - s)) * hx
      · rw [eq_div_iff h2c] at hx
        linear_combination (2 * c * x - (a - d + s)) * hx
    have hquad : a * x + b = x * (c * x + d) := by
      have h4c_quad : (4 * c) * (a * x + b - x * (c * x + d)) = 0 := by
        linear_combination -hfac - hs
      rcases mul_eq_zero.mp h4c_quad with h4c | hsub
      · rcases mul_eq_zero.mp h4c with h4 | hc0
        · linarith
        · exact False.elim (hc hc0)
      · linear_combination hsub
    have hcd : c * x + d ≠ 0 := by
      intro hcd0
      have h10 : (1 : ℝ) = 0 := by
        linear_combination -had - c * hquad + (a - c * x) * hcd0
      linarith
    refine ⟨hcd, ?_⟩
    rw [div_eq_iff hcd]
    exact hquad
