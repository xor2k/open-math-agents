import OMAStatements.S_oeis_a275122
import Mathlib

open OMA.S_oeis_a275122

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) := by
  intro h
  have hc : (oddCells (2 ^ (2 : ℕ) - 1)).length = 25 := by decide
  obtain ⟨depth, e, _⟩ := h 2
  have hcard : (oddCells (2 ^ (2 : ℕ) - 1)).length = 7 ^ depth := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [hc] at hcard
  cases depth with
  | zero => norm_num at hcard
  | succ d =>
    have hm := congrArg (fun n : ℕ => n % 7) hcard
    simp [pow_succ] at hm
