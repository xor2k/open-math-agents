import OMAStatements.S_mo_358900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358900.main := by
  refine ⟨fun a => ⟨fun h n m hm => ?_, fun h n m => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (mul_eq_zero.mp (h n k)).resolve_left (Nat.cast_add_one_ne_zero k)
  · rw [h n (m+1) (Nat.succ_pos m), mul_zero]
  · intro a L R n
    cases n with
    | zero => simp [L, R]
    | succ k =>
      simp only [L, R, Nat.add_sub_cancel]
      push_cast
      ring
