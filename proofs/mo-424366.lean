import OMAStatements.S_mo_424366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    have key : ∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
    have h2 : ∃ a b, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hc
      exact h fun a b hab => by by_contra hh; exact hc ⟨a, b, hab, hh⟩
    obtain ⟨a, b, hab, hn⟩ := h2
    obtain ⟨c, h1, h2⟩ := key a b hab
    exact ⟨a, b, c, hab, h1, h2, fun h => hn h.1⟩
