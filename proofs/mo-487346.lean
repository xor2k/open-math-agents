import OMAStatements.S_mo_487346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487346.main := by
  intro V E hempty _ _ hrep a P
  by_cases h : ∃ x0, E x0 a ∧ P x0
  · obtain ⟨x0, hx0, hP0⟩ := h
    obtain ⟨b, hb⟩ := hrep a (fun x y => (P x ∧ y = x) ∨ (¬ P x ∧ y = x0)) (by
      intro x _
      by_cases hx : P x
      · exact ⟨x, Or.inl ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => h.2) (fun h => absurd hx h.1)⟩
      · exact ⟨x0, Or.inr ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => absurd h.1 hx) (fun h => h.2)⟩)
    refine ⟨b, fun y => (hb y).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, hxa, ⟨hx, rfl⟩ | ⟨_, rfl⟩⟩
      · exact ⟨hxa, hx⟩
      · exact ⟨hx0, hP0⟩
    · rintro ⟨hya, hy⟩
      exact ⟨y, hya, Or.inl ⟨hy, rfl⟩⟩
  · obtain ⟨e, he⟩ := hempty
    exact ⟨e, fun x => ⟨fun hx => absurd hx (he x), fun hx => absurd ⟨x, hx⟩ h⟩⟩
