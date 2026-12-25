import OMAStatements.S_mo_236499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236499.main := by
  have hcoeff : ∀ (R : Type) [CommRing R] (f : PowerSeries R) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative R f) =
        (n : R) * PowerSeries.coeff n f := by
    intro R _ f n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  refine ⟨hcoeff, ?_, ?_, ?_⟩
  · intro R _ f g
    rw [Derivation.leibniz]
    ring
  · intro K _ _ f
    constructor
    · intro h
      ext n
      cases n with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m =>
        have hc := congrArg (PowerSeries.coeff (m + 1)) h
        rw [hcoeff K f (m + 1), map_zero] at hc
        have hm : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m)]
        exact (mul_eq_zero.mp hc).resolve_left hm
    · intro h
      ext n
      rw [hcoeff K f n, map_zero, h]
      cases n with
      | zero => simp
      | succ m => simp [PowerSeries.coeff_C, Nat.succ_ne_zero]
  · intro R _ f g h
    ext n
    have hc := congrArg (PowerSeries.coeff (n + 1)) h
    simpa [PowerSeries.coeff_succ_X_mul] using hc
