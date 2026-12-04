import OMAStatements.S_oeis_a341920

open OMA.S_oeis_a341920

lemma OMA.oeis_a341920_choose_step (n : ℕ) :
    (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) *
      (2 * ((n : ℚ) + 1) * (2 * n + 1)) =
    (Nat.choose (3 * n) n : ℚ) * (3 * (3 * (n : ℚ) + 1) * (3 * n + 2)) := by
  have hc (m : ℕ) :
      (Nat.choose (3 * m) m : ℚ) * (m.factorial : ℚ) * ((2 * m).factorial : ℚ) =
        ((3 * m).factorial : ℚ) := by
    have hm := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rw [show 3 * m - m = 2 * m by omega] at hm
    exact_mod_cast hm
  have hf (m : ℕ) :
      ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf2 :
      ((2 * (n + 1)).factorial : ℚ) =
        (2 * (n : ℚ) + 2) * (2 * n + 1) * ((2 * n).factorial : ℚ) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, hf, hf]
    push_cast
    ring
  have hf3 :
      ((3 * (n + 1)).factorial : ℚ) =
        (3 * (n : ℚ) + 3) * (3 * n + 2) * (3 * n + 1) * ((3 * n).factorial : ℚ) := by
    rw [show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega, hf, hf, hf]
    push_cast
    ring
  have hs := hc (n + 1)
  rw [hf, hf2, hf3, ← hc n] at hs
  have hnpos : (0 : ℚ) < (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  have h2npos : (0 : ℚ) < ((2 * n).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos (2 * n)
  apply mul_right_cancel₀ (show ((n : ℚ) + 1) * (n.factorial : ℚ) *
      ((2 * n).factorial : ℚ) ≠ 0 by positivity)
  linear_combination hs

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hsub : (5 * (n : ℚ) - 3) ≠ 0 := by linarith
  have hstep := OMA.oeis_a341920_choose_step n
  unfold a
  push_cast
  field_simp [hsub]
  linear_combination ((5 * (n : ℚ) + 2) * (n + 2) * (2 * n + 5) * (2 * n + 3)) * hstep
