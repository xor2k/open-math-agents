import OMAStatements.S_mo_449823
import Mathlib

open OMA.S_mo_449823

theorem OMA.solution : type_of% @OMA.S_mo_449823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β
    ext n
    have hX : ∀ (f : PowerSeries ℤ) (k : ℕ),
        PowerSeries.coeff k (PowerSeries.X * f) = if k = 0 then 0 else PowerSeries.coeff (k - 1) f := by
      intro f k
      cases k with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * powSum α β) =
        if n < 2 then 0 else PowerSeries.coeff (n - 2) (powSum α β) := by
      rw [sq, mul_assoc, hX]
      cases n with
      | zero => simp
      | succ n =>
        rw [hX]
        cases n with
        | zero => simp
        | succ n => simp
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
      PowerSeries.coeff_C_mul, hX, hX2]
    have h1 : PowerSeries.coeff n (2 : PowerSeries ℤ) = if n = 0 then 2 else 0 := by
      simpa using PowerSeries.coeff_C (R := ℤ) n 2
    have hX1 : PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) = if n = 1 then 1 else 0 :=
      PowerSeries.coeff_X n
    rw [h1, hX1]
    cases n with
    | zero =>
      simp [powSum]
    | succ n =>
      cases n with
      | zero =>
        simp [powSum]
        ring
      | succ n =>
        simp only [show ¬ n + 2 < 2 by omega, ↓reduceIte, show n + 2 ≠ 0 by omega,
          show n + 2 ≠ 1 by omega, show n + 2 - 1 = n + 1 by omega,
          show n + 2 - 2 = n by omega, powSum, PowerSeries.coeff_mk]
        simp only [mul_zero, sub_zero]
        ring
  · intro q α β
    dsimp only
    constructor <;> ring
  · have hc1 : ellCount 1 = 4 := by decide
    have hc2 : ellCount 2 = 2 := by decide
    refine ⟨by decide, by decide, hc1, hc2, by omega, ?_, ?_, ?_⟩
    · intro heq
      have h := congrArg (fun p : Polynomial ℤ => p.coeff 1) heq
      rw [hc1, hc2] at h
      simp [frobPoly] at h
    · rw [hc1]; norm_num
    · rw [hc2]; norm_num
