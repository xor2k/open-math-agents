import OMAStatements.S_mo_176532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_176532.main := by
  intro K _ _ r m n A B P Q x y hPQ hQP hAB hx hy
  have h : ∀ i, (A i).trace = (B i).trace := by
    intro i
    calc (A i).trace = (A i * (P i * Q i)).trace := by rw [hPQ i, Matrix.mul_one]
      _ = (P i * (B i * Q i)).trace := by rw [← Matrix.mul_assoc, hAB i, Matrix.mul_assoc]
      _ = (B i * (Q i * P i)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (B i).trace := by rw [hQP i, Matrix.mul_one]
  have hxy : (x : K) = (y : K) := by
    rw [hx, hy]
    exact Finset.sum_congr rfl fun i _ => by rw [h i]
  exact Nat.cast_injective hxy
