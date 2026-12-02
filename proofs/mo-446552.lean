import OMAStatements.S_mo_446552
import Mathlib

open Finset OMA.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ y : Set.Icc (0:ℝ) 1, (y:ℝ) - n * |x - y| ≤ x := by
    intro y
    have h1 : |x - y| ≤ n * |x - y| := le_mul_of_one_le_left (abs_nonneg _) hn'
    have h2 : (y:ℝ) - x ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y, rfl⟩; exact key y
  · apply le_csSup ⟨x, by rintro _ ⟨y, rfl⟩; exact key y⟩
    exact ⟨⟨x, hx⟩, by simp⟩
