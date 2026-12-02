import OMAStatements.S_mo_188699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  have : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    rw [← map_mul, ← map_mul, mul_comm]
  have h := this (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert h; decide
