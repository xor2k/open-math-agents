import OMAStatements.S_oeis_a280580
import Mathlib

namespace A280580

open PowerSeries OMA.S_oeis_a280580

/-- The triangle in terms of Catalan numbers. -/
theorem T_add (k m : ℕ) : T (k + m) k = (2 * (k + m)).choose (2 * k) * catalan m := by
  have h1 : 2 * (k + m) - 2 * k = 2 * m := by omega
  have h2 : k + m - k = m := by omega
  have h3 : k + m + 1 - k = m + 1 := by omega
  rw [T, h1, h2, h3, Nat.mul_div_assoc _ ⟨catalan m, ?_⟩, catalan_eq_centralBinom_div,
    Nat.centralBinom]
  exact (succ_mul_catalan_eq_centralBinom m).symm

theorem catalan_fact (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * (catalan m : ℚ) * (m.factorial : ℚ) * (m.factorial : ℚ)
      = ((2 * m).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2 : 2 * m - m = m := by omega
  rw [h2, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  exact_mod_cast h

theorem choose_fact (k m : ℕ) :
    (((2 * (k + m)).choose (2 * k) : ℕ) : ℚ) * ((2 * k).factorial : ℚ) * ((2 * m).factorial : ℚ)
      = ((2 * (k + m)).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * (k + m) by omega)
  have h2 : 2 * (k + m) - 2 * k = 2 * m := by omega
  rw [h2] at h
  exact_mod_cast h

theorem term (k m : ℕ) :
    (-1 : ℚ) ^ k * (T (k + m) k : ℚ) * b k
      = (-1) ^ (k + m) * ((2 * (k + m)).factorial : ℚ) * (coeff k E⁻¹ * coeff m E) := by
  have hs : ((-1 : ℚ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]; simp
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have hc := catalan_fact m
  have hch := choose_fact k m
  rw [T_add, b, E, coeff_mk, ← hch, Nat.factorial_succ, pow_add]
  rw [← hc]
  push_cast at hm1 ⊢
  generalize (coeff k (PowerSeries.mk fun m : ℕ =>
          (-1 : ℚ) ^ m / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)))⁻¹) = c
  generalize (((2 * (k + m)).choose (2 * k) : ℕ) : ℚ) = A
  generalize ((2 * k).factorial : ℚ) = F
  generalize (catalan m : ℚ) = C
  generalize (m.factorial : ℚ) = M at hm ⊢
  generalize (-1 : ℚ) ^ m = s at hs ⊢
  generalize (-1 : ℚ) ^ k = t
  field_simp
  linear_combination (-t * A * C * F * c) * hs

theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (T n k : ℚ) * b k = if n = 0 then 1 else 0 := by
  intro n
  have hE : constantCoeff E ≠ 0 := by simp [E]
  have h := congrArg (coeff n) (PowerSeries.inv_mul_cancel E hE)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i E⁻¹ * coeff j E), coeff_one] at h
  have key : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (T n k : ℚ) * b k
      = (-1) ^ n * ((2 * n).factorial : ℚ)
        * ∑ k ∈ Finset.range (n + 1), coeff k E⁻¹ * coeff (n - k) E := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by have := Finset.mem_range.mp hk; omega⟩
    rw [Nat.add_sub_cancel_left]
    exact term k m
  rw [key, h]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

end A280580

theorem OMA.solution : type_of% @OMA.S_oeis_a280580.main := A280580.main
