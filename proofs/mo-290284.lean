import OMAStatements.S_mo_290284
import Mathlib

open OMA.S_mo_290284

theorem OMA.solution : type_of% @OMA.S_mo_290284.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; constructor <;> omega
  · intro d k hk
    have h1 : (1 + Polynomial.C d * Polynomial.X) * chernThreefoldPoly d =
        1 + Polynomial.C (5 : ℤ) * Polynomial.X + Polynomial.C (10 : ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (10 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (d * c3Threefold d) * Polynomial.X ^ 4 := by
      unfold chernThreefoldPoly c3Threefold
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have h2 : (1 + Polynomial.X : Polynomial ℤ) ^ 5 =
        1 + Polynomial.C (5 : ℤ) * Polynomial.X + Polynomial.C (10 : ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (10 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (5 : ℤ) * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 := by
      simp only [map_ofNat]
      ring
    rw [h1, h2]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X] <;>
      norm_num
  · unfold chiThreefold c3Threefold
    norm_num
  · unfold chiThreefold c3Threefold
    norm_num
