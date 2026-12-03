import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  fin_cases x
  · contradiction
  · rfl
  · calc f _ = f (2 * 1) := rfl
      _ = f 1 := hf 1
  · calc f _ = f (2 * 4) := rfl
      _ = f 4 := hf 4
      _ = f (2 * 2) := rfl
      _ = f 2 := hf 2
      _ = f (2 * 1) := rfl
      _ = f 1 := hf 1
  · calc f _ = f (2 * 2) := rfl
      _ = f 2 := hf 2
      _ = f (2 * 1) := rfl
      _ = f 1 := hf 1
