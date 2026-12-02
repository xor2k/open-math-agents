import OMAStatements.S_mo_434656
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hmul : (X ^ n + C s) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
    ring_nf
    simp [C_pow]
  have hcop : IsCoprime (X ^ n + C s) (X ^ n - C s) := by
    refine ⟨C (2 * s)⁻¹, -C (2 * s)⁻¹, ?_⟩
    have h2s : (2 * s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs
    calc
      C (2 * s)⁻¹ * (X ^ n + C s) + -C (2 * s)⁻¹ * (X ^ n - C s)
        = C (2 * s)⁻¹ * ((X ^ n + C s) - (X ^ n - C s)) := by ring
      _ = C (2 * s)⁻¹ * C (2 * s) := by
        congr 1
        simp [map_mul, map_ofNat]
        ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ h2s, C_1]
  have hdvd1 : X ^ n + C s ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd (monic_X_pow_add_C s hn.ne')]
    rw [sub_modByMonic, h1, sub_self]
  have hdvd2 : X ^ n - C s ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_C s hn.ne')]
    rw [sub_modByMonic, h2, sub_self]
  have hdvd : X ^ (2 * n) - C (s ^ 2) ∣ P - Q := by
    rw [← hmul]
    exact hcop.mul_dvd hdvd1 hdvd2
  have hmon : (X ^ (2 * n) - C (s ^ 2)).Monic :=
    monic_X_pow_sub_C (s ^ 2) (Nat.mul_pos two_pos hn).ne'
  rw [← sub_eq_zero, ← sub_modByMonic, modByMonic_eq_zero_iff_dvd hmon]
  exact hdvd
