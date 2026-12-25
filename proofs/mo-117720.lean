import OMAStatements.S_mo_117720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117720.main := by
  intro X I G _ _ _ act P h hS
  have hP : ∀ i, Set.Countable {x | P i x} := by
    intro i
    by_cases hne : ∃ x0, P i x0
    · obtain ⟨x0, hx0⟩ := hne
      exact (Set.countable_range (fun g => act g x0)).mono (fun y hy => h i x0 y hx0 hy)
    · push Not at hne
      convert Set.countable_empty (α := X)
      ext x
      simp [hne]
  have hU := hS.union (Set.countable_iUnion hP)
  have : (Set.univ : Set X).Countable := by
    refine hU.mono ?_
    intro x _
    by_cases hx : ∃ i, P i x
    · obtain ⟨i, hi⟩ := hx
      exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push Not at hx
      exact Or.inl hx
  exact Set.not_countable_univ this
