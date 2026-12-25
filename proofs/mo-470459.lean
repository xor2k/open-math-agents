import OMAStatements.S_mo_470459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470459.main := by
  intro A B C _ _ _ i δ s hi hex hs
  have hz : ∀ a, δ (i a) = 0 := fun a => (hex _).2 ⟨a, rfl⟩
  constructor
  · rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 : i a + s c = i a' + s c' := h
    have h2 := congrArg δ h1
    rw [map_add, map_add, hz, hz, hs, hs, zero_add, zero_add] at h2
    subst h2
    have h3 := hi (add_right_cancel h1)
    subst h3
    rfl
  · intro b
    obtain ⟨a, ha⟩ := (hex (b - s (δ b))).1 (by rw [map_sub, hs, sub_self])
    refine ⟨(a, δ b), ?_⟩
    change i a + s (δ b) = b
    rw [ha, sub_add_cancel]
