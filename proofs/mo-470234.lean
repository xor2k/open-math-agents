import OMAStatements.S_mo_470234

open OMA.S_mo_470234

theorem OMA.solution : type_of% @OMA.S_mo_470234.main := by
  intro q u v w z a b c d t L hu hv hw hz he
  have hn : L ≠ 0 := Polynomial.X_sub_C_ne_zero t
  have hzero : L.eval t = 0 := by simp [L]
  have h : L ^ (a + d) * (u * z) = L ^ (c + b) * (w * v) := by
    rw [pow_add, pow_add]
    convert he using 1 <;> ring
  have bound : ∀ (i j : ℕ) (P Q : Polynomial ℚ), P.eval t ≠ 0 →
      L ^ i * P = L ^ j * Q → j ≤ i := by
    intro i j P Q hp eq
    by_contra! hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at eq
    have ep := mul_left_cancel₀ (pow_ne_zero i hn) eq
    apply hp
    rw [ep, Polynomial.eval_mul, hzero, zero_mul]
  have h₁ := bound (a + d) (c + b) (u * z) (w * v) (by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hz) h
  have h₂ := bound (c + b) (a + d) (w * v) (u * z) (by rw [Polynomial.eval_mul]; exact mul_ne_zero hw hv) h.symm
  omega
