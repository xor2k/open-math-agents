import OMAStatements.S_mo_362373
import Mathlib

open OMA.S_mo_362373

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    apply Matrix.ext
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [mul_assoc, mul_comm, mul_left_comm]
