import OMAStatements.S_mo_182360
import Mathlib

private lemma rot (a b t : ℝ) :
    (a*Real.cos t-b*Real.sin t)^2 + (a*Real.sin t+b*Real.cos t)^2 = a^2+b^2 := by
  have := Real.sin_sq_add_cos_sq t
  nlinarith [this]

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨rot a b t, rot c d (k*t)⟩⟩
  by_contra hc
  simp only [not_or, not_not] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hb : b = 0 := by linarith
  have hd : d = 0 := by
    have := mul_eq_zero.mp h3
    exact this.resolve_left (by linarith)
  have hc' : c = 0 := by
    have := mul_eq_zero.mp h4
    exact this.resolve_left hk.ne'
  subst hb hd hc'
  have : a = 0 := h2
  subst this
  norm_num at h
