import OMAStatements.S_mo_401958
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_401958.main := by
  intro A _ hu
  refine ⟨{
    carrier := {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}
    zero_mem' := ?_
    one_mem' := ?_
    add_mem' := ?_
    mul_mem' := ?_
    neg_mem' := ?_
  }, rfl⟩
  · rintro x y ⟨C, hx⟩ ⟨D, hy⟩
    refine ⟨C * D, fun n => ?_⟩
    rw [mul_pow]
    exact norm_mul_le_of_le (hx n) (hy n)
  · exact ⟨‖(1 : A)‖, fun n => by simp⟩
  · rintro x y ⟨C, hx⟩ ⟨D, hy⟩
    refine ⟨C * D, fun n => ?_⟩
    have bound (k i j : ℕ) : ‖(x + y) ^ k * x ^ i * y ^ j‖ ≤ C * D := by
      induction k generalizing i j with
      | zero =>
        rw [pow_zero, one_mul]
        exact norm_mul_le_of_le (hx i) (hy j)
      | succ k ih =>
        rw [show (x + y) ^ (k + 1) * x ^ i * y ^ j =
            (x + y) ^ k * x ^ (i + 1) * y ^ j +
            (x + y) ^ k * x ^ i * y ^ (j + 1) by ring]
        exact (hu _ _).trans (max_le (ih _ _) (ih _ _))
    simpa using bound n 0 0
  · refine ⟨‖(1 : A)‖, ?_⟩
    rintro (_ | n)
    · simp
    · simpa using norm_nonneg (1 : A)
  · rintro x ⟨C, hx⟩
    refine ⟨C, fun n => ?_⟩
    rw [neg_pow]
    rcases neg_one_pow_eq_or (R := A) n with h | h <;> simpa [h] using hx n
