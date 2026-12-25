import OMAStatements.S_mo_257511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257511.main := by
  intro R _ p u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      have h1 := h 1 0
      rw [Prod.mk.injEq] at h1
      obtain ⟨h2, h3⟩ := h1
      exact ⟨by linear_combination h2, by linear_combination h3⟩
    · rintro ⟨rfl, rfl⟩ x y
      exact Prod.ext (by ring) (by ring)
  · intro a c
    ring
  · intro x y
    exact Prod.ext (by ring) (by ring)
  · intro E hE h
    have h1 := congrArg Prod.fst (h 1 0)
    apply hE
    dsimp only at h1
    linear_combination -h1
