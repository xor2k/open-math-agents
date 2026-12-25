import OMAStatements.S_mo_294414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294414.main := by
  intro a b c h
  have ha : 0 < a := by
    have h1 := h (1, 0) (by simp)
    simpa [OMA.S_mo_294414.metricSq] using h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨z, w⟩ huv
    simp only [OMA.S_mo_294414.shear, Prod.mk.injEq] at huv ⊢
    obtain ⟨h1, h2⟩ := huv
    exact ⟨by linarith, h2⟩
  · rintro ⟨x, y⟩
    exact ⟨(x - y, y), by simp [OMA.S_mo_294414.shear]⟩
  · intro u v
    simp only [OMA.S_mo_294414.area, OMA.S_mo_294414.shear]
    ring
  · by_contra hne
    push Not at hne
    have h1 := hne (1, 1)
    have h2 := hne (-1, 1)
    simp only [OMA.S_mo_294414.metricSq, OMA.S_mo_294414.shear] at h1 h2
    linarith
