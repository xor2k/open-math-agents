import OMAStatements.S_mo_301754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1 : 0 < 1 + a := by linarith
  by_cases hf : 0 ≤ f + g
  · rw [if_pos hf]
    constructor
    · intro h
      by_cases hg : 0 ≤ g + w
      · rw [max_eq_right hg] at h
        rw [eq_div_iff h1.ne']
        nlinarith
      · push_neg at hg
        rw [max_eq_left hg.le] at h
        linarith
    · intro h
      have hw : w * (1 + a) = f - a * g := by rw [h]; field_simp
      have hg : 0 ≤ g + w := by
        have : (g + w) * (1 + a) = f + g := by nlinarith
        by_contra hc
        push_neg at hc
        nlinarith
      rw [max_eq_right hg]; nlinarith
  · rw [if_neg hf]
    push_neg at hf
    constructor
    · intro h
      by_cases hg : 0 ≤ g + w
      · rw [max_eq_right hg] at h
        nlinarith
      · push_neg at hg
        rw [max_eq_left hg.le] at h
        linarith
    · intro h
      subst h
      rw [max_eq_left (by linarith)]; ring
