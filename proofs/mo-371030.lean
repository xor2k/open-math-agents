import OMAStatements.S_mo_371030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  unfold OMA.S_mo_371030.S
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; simp
  · intro x y h; exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h
  · intro x
    cases x using ENat.recTopCoe with
    | top => right; exact ⟨⊤, by simp⟩
    | coe n =>
      cases n with
      | zero => left; rfl
      | succ m => right; exact ⟨m, by simp⟩
  · intro x; simp
  · intro x y; ring
  · intro x; simp
  · intro x y; simp [mul_add]
  · intro a; exact ⟨⊤, by simp⟩
