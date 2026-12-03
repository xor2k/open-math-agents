import OMAStatements.S_mo_255022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  rw [show q*y*x = q*x*y by ring]
  field_simp
