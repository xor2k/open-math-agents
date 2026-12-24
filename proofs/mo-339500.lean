import OMAStatements.S_mo_339500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339500.main := by
  intro K _ _ t a b x h
  induction h with
  | one a b h ha hb => exact ⟨ha, hb, by rw [h]; simp⟩
  | @glue a b c x y _ _ ih1 ih2 =>
    obtain ⟨ha, hb, hx⟩ := ih1
    obtain ⟨_, hc, hy⟩ := ih2
    refine ⟨ha, hc, ?_⟩
    have key : (OMA.S_mo_339500.det a b : K) * OMA.S_mo_339500.w t c
        + (OMA.S_mo_339500.det b c : K) * OMA.S_mo_339500.w t a
        = (OMA.S_mo_339500.det a c : K) * OMA.S_mo_339500.w t b := by
      simp only [OMA.S_mo_339500.det, OMA.S_mo_339500.w]
      push_cast
      ring
    rw [hx, hy]
    field_simp
    linear_combination -key
