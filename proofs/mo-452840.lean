import OMAStatements.S_mo_452840
import Mathlib

open OMA.S_mo_452840

theorem OMA.solution : type_of% @OMA.S_mo_452840.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ a ha
    have hder : ((Polynomial.X : Polynomial K) ^ a).derivative =
        Polynomial.C (a : K) * Polynomial.X ^ (a - 1) := by
      rw [Polynomial.derivative_X_pow]
    refine ⟨hder, ?_, ?_⟩
    · rw [hder]; exact dvd_mul_left _ _
    · rw [hder]
      rintro ⟨q, hq⟩
      have hc := congrArg (fun p : Polynomial K => p.coeff (a - 1)) hq
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)] at hc
      have hne : (a : K) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      exact hne hc
  · intro d a _
    have h : (∑ i : Fin d, ((a i : ℤ) - 1)) = (∑ i : Fin d, (a i : ℤ)) - (d : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    exact ⟨h, by linarith⟩
  · intro a r ha hr
    exact ⟨Nat.div_eq_of_lt hr, Nat.div_eq_of_lt (by omega), Nat.div_self (by omega)⟩
  · intro p _
    rw [Polynomial.derivative_X_pow]
    simp
