import OMAStatements.S_mo_321475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321475.main := by
  intro G A _ _
  refine ⟨fun f hf => ⟨fun x => f x 1, fun g x => ?_⟩,
    fun c hc => ⟨fun h x => c x h 1, fun g h x => ?_⟩⟩
  · have h1 := hf x g 1
    rw [one_mul] at h1
    exact eq_sub_of_add_eq h1.symm
  · have h1 := hc x g h 1
    rw [one_mul] at h1
    rw [← sub_eq_zero, ← h1]
    abel
