import OMAStatements.S_mo_402575
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r h0 h1 K J
  have hr : (1 - r^2) ≠ 0 := by nlinarith
  have hr2 : (1 + r) ≠ 0 := by linarith
  have hs : (∑ i, ∑ j, J i j) = 2/(1+r) := by
    simp only [J, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    field_simp
    ring
  refine ⟨?_, hs, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · rw [hs, div_le_iff₀ (by linarith)]; linarith
