import OMAStatements.S_oeis_a353717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  intro a _ hb
  have key : ∀ n, OMA.S_oeis_a353717.index a (a n) = (n : ℤ) := by
    intro n
    have h : ∃ k, a k = a n := ⟨n, rfl⟩
    unfold OMA.S_oeis_a353717.index
    rw [dif_pos h]
    have : Nat.find h = n := hb.injective (Nat.find_spec h)
    rw [this]
  refine ⟨key, fun n => ?_⟩
  obtain ⟨m, rfl⟩ := hb.surjective n
  rw [key]
  simp
