import OMAStatements.S_mo_168333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168333.main := by
  intro G H _ _ _ _ _ _ _ _ _ _
  refine ⟨(TensorProduct.lift.equiv (RingHom.id ℤ) _ _ _).symm.toAddEquiv, ?_⟩
  intro f g h
  rfl
