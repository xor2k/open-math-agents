import OMAStatements.S_mo_310015
import Mathlib

open OMA.S_mo_310015

theorem OMA.solution : type_of% @OMA.S_mo_310015.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) d(M x D^2) = M x S^1 when dM = 0 and dD^2 = S^1
    intro R _ bd M D2 S1 hleib hM hD2
    rw [hleib, hM, zero_mul, zero_add, hD2]
  · -- (2) ZMod 2 cobordism arithmetic
    decide
  · -- (3) Infinite order of signature(CP^2) = 1 vs 0
    intro σCP2 σS4 h1 h0 k hk; rw [h1, h0, mul_one]; exact hk
  · -- (4) Total Stiefel-Whitney polynomial (1 + X)(1 + X^2) over ZMod 2
    dsimp only
    have hp : (1 + Polynomial.X : Polynomial (ZMod 2)) * (1 + Polynomial.X ^ 2) =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
    rw [hp]
    have hc0 : (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)).coeff 0 = 1 := by
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hc1 : (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)).coeff 1 = 1 := by
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hc2 : (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)).coeff 2 = 1 := by
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hc3 : (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)).coeff 3 = 1 := by
      simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    exact ⟨hc0, hc1, hc2, hc3, by rw [hc2, hc3]; norm_num, by rw [hc2, hc3]; decide⟩
