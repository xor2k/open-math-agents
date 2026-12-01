import OMAStatements.S_mo_401389

open scoped BigOperators
open OMA.S_mo_401389

/-- The recurrence also holds at zero because the lower-degree term has coefficient zero. -/
private theorem hermite_recurrence (n : ℕ) (x : ℝ) :
    hermite (n + 1) x = 2 * x * hermite n x - 2 * (n : ℝ) * hermite (n - 1) x := by
  cases n with
  | zero => simp [hermite]
  | succ n => rfl

private theorem boundary_zero (x y : ℝ) : boundary 0 x y = 1 := by
  by_cases h : x = y
  · simp [boundary, h, hermite]
  · simp only [boundary, if_neg h, hermite, Nat.factorial_zero, Nat.cast_one, mul_one]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))).mpr
    ring

/-- Subtracting consecutive Christoffel–Darboux kernels leaves a single Hermite product. -/
private theorem boundary_succ (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y =
      boundary n x y +
        hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) := by
  have hscale : (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) =
      (2 * ((n : ℝ) + 1)) * (2 ^ n * (n.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  by_cases hxy : x = y
  · subst y
    have hnum :
        ((n : ℝ) + 1 + 1) * hermite (n + 1) x ^ 2 -
            ((n : ℝ) + 1) * hermite n x * hermite (n + 1 + 1) x =
          (2 * ((n : ℝ) + 1)) *
              (((n : ℝ) + 1) * hermite n x ^ 2 -
                (n : ℝ) * hermite (n - 1) x * hermite (n + 1) x) +
            hermite (n + 1) x ^ 2 := by
      rw [hermite_recurrence (n + 1) x]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right]
      linear_combination ((n : ℝ) + 1) * hermite (n + 1) x * hermite_recurrence n x
    simp only [boundary, if_true, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right,
      hnum, hscale]
    field_simp [hn, hf]
  · have hnum :
        hermite (n + 1 + 1) x * hermite (n + 1) y -
            hermite (n + 1) x * hermite (n + 1 + 1) y =
          (2 * ((n : ℝ) + 1)) *
              (hermite (n + 1) x * hermite n y - hermite n x * hermite (n + 1) y) +
            2 * (x - y) * (hermite (n + 1) x * hermite (n + 1) y) := by
      rw [hermite_recurrence (n + 1) x, hermite_recurrence (n + 1) y]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right]
      ring
    have hden : (2 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) * (x - y) =
        (2 * ((n : ℝ) + 1)) * (2 ^ (n + 1) * (n.factorial : ℝ) * (x - y)) := by
      rw [pow_succ (2 : ℝ) (n + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    simp only [boundary, if_neg hxy, hnum, hden, hscale]
    rw [pow_succ (2 : ℝ) n]
    field_simp [hn, hf, sub_ne_zero.mpr hxy]

private theorem boundary_eq_sum (n : ℕ) (x y : ℝ) :
    boundary n x y =
      ∑ k ∈ Finset.range (n + 1), hermite k x * hermite k y / (2 ^ k * k.factorial) := by
  induction n with
  | zero => simp [boundary_zero, hermite]
  | succ n ih => rw [Finset.sum_range_succ, boundary_succ, ih]

/-- Finite summation by parts, adapted from `abel_range` in Erdos375.erdos_375.variants.bounded_gap.R1.H1.lean. -/
private theorem sum_range_by_parts (weights sums : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), weights k * (sums (k + 1) - sums k)) =
      weights N * sums (N + 1) - weights 0 * sums 0 +
        ∑ k ∈ Finset.range N, (weights k - weights (k + 1)) * sums (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  let a (k : ℕ) : ℝ := hermite k x * hermite k y / (2 ^ k * k.factorial)
  let sums (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, a j
  have hsucc (k : ℕ) : sums (k + 1) - sums k = a k := by
    simp [sums, Finset.sum_range_succ]
  have hb (k : ℕ) : sums (k + 1) = boundary k x y := (boundary_eq_sum k x y).symm
  calc
    _ = ∑ k ∈ Finset.range (N + 1), t ^ k * (sums (k + 1) - sums k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hsucc]
      dsimp [a]
      ring
    _ = _ := by
      rw [sum_range_by_parts (fun k => t ^ k) sums N]
      simp only [hb, show sums 0 = 0 by simp [sums], mul_zero, sub_zero, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ]
      ring
