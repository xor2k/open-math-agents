import OMAStatements.S_mo_251707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251707.main := by
  intro X h m D d ε C B E hε hE hN h1 h2
  apply (hE.union (hN (2 * (B + C) / ε))).subset
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_cases hxE : x ∈ E
  · exact Or.inl hxE
  · right
    simp only [Set.mem_setOf_eq]
    rw [le_div_iff₀ hε]
    have := h1 x hxE
    have := h2 x
    nlinarith
