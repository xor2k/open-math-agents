import OMAStatements.S_mo_417638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417638.main := by
  intro G _ p q h
  induction h with
  | refl => exact ⟨1, Or.inl (by simp)⟩
  | @tail r s _ hs ih =>
    have key : ∃ k : G, OMA.S_mo_417638.Comm G s = k * OMA.S_mo_417638.Comm G r * k⁻¹ ∨
        OMA.S_mo_417638.Comm G s = k * (OMA.S_mo_417638.Comm G r)⁻¹ * k⁻¹ := by
      rcases hs with rfl | rfl | rfl
      · exact ⟨r.1, Or.inl (by simp only [OMA.S_mo_417638.Comm]; group)⟩
      · exact ⟨r.1⁻¹, Or.inr (by simp only [OMA.S_mo_417638.Comm]; group)⟩
      · exact ⟨1, Or.inr (by simp only [OMA.S_mo_417638.Comm]; group)⟩
    obtain ⟨g, hg⟩ := ih
    obtain ⟨k, hk⟩ := key
    refine ⟨k * g, ?_⟩
    rcases hg with hg | hg <;> rcases hk with hk | hk <;> rw [hk, hg]
    · left; group
    · right; group
    · right; group
    · left; group
