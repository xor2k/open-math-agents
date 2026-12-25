import OMAStatements.S_mo_289287

/-!
# Two flop involutions whose composite has infinite order

Source: https://mathoverflow.net/questions/289287
Credit: @Kay0k1

Proof by induction on the first column of the powers of A * B, with the invariant
a >= n + 1, a + 5 c >= 0, c <= 0. Scope: lattice level obstruction only, geometry not formalized.
Partial fit.
-/

open OMA.S_mo_289287

theorem OMA.solution : type_of% @OMA.S_mo_289287.main := by
  have hA : A * A = 1 := by
    unfold A; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hB : B * B = 1 := by
    unfold B; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have m00 : (A * B) 0 0 = 35 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have m01 : (A * B) 0 1 = 6 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have m10 : (A * B) 1 0 = -6 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have m11 : (A * B) 1 1 = -1 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨M, hM⟩ : ∃ M, M = A * B := ⟨_, rfl⟩
  rw [← hM] at m00 m01 m10 m11
  show A * A = 1 ∧ B * B = 1 ∧
    ∀ n : ℕ, ((n : ℤ) + 1 ≤ ((A * B) ^ n) 0 0 ∧ (0 < n → (A * B) ^ n ≠ 1))
  rw [← hM]
  have key : ∀ n : ℕ, (n : ℤ) + 1 ≤ (M ^ n) 0 0 ∧ 0 ≤ (M ^ n) 0 0 + 5 * (M ^ n) 1 0 ∧
      (M ^ n) 1 0 ≤ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e0 : (M ^ (k + 1)) 0 0 = 35 * (M ^ k) 0 0 + 6 * (M ^ k) 1 0 := by
        rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, m00, m01]
      have e1 : (M ^ (k + 1)) 1 0 = -6 * (M ^ k) 0 0 + -1 * (M ^ k) 1 0 := by
        rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, m10, m11]
      have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      rw [e0, e1]
      push_cast
      refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hA, hB, fun n => ⟨(key n).1, fun hn h => ?_⟩⟩
  have h1 := (key n).1
  rw [h] at h1
  simp at h1
  omega
