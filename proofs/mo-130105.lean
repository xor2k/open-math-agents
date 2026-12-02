import OMAStatements.S_mo_130105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, hi⟩
  have key : ∀ x y : Fin n → ℤ, (∀ i ≠ j, x i = y i) → ∑ i, x i = ∑ i, y i + (x j - y j) := by
    intro x y h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ y (Finset.mem_univ j)]
    rw [Finset.sum_congr rfl (fun i hi' => h i (Finset.ne_of_mem_erase hi'))]
    ring
  rw [key x y hi]
  rcases hj with h | h <;> rw [h] <;> omega
