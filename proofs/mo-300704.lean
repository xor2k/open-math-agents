import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.mk.inj h).1⟩
  simp only [Prod.mk.injEq]
  constructor
  · intro h; rw [← h.2]
  · intro h; subst h; simp
