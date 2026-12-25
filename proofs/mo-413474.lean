import OMAStatements.S_mo_413474
import Mathlib

namespace OMA_Helpers
open PowerSeries

lemma exists_td : ∃ Td : PowerSeries ℚ, Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X := by
  have h : (X : PowerSeries ℚ) ∣ (1 - rescale (-1 : ℚ) (exp ℚ)) := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_rescale]
    simp
  obtain ⟨V, hV⟩ := h
  have h1 : constantCoeff V = 1 := by
    have := congrArg (coeff 1) hV
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at this
    rw [← coeff_zero_eq_constantCoeff_apply, ← this]
    simp [coeff_rescale, coeff_exp, coeff_one]
  refine ⟨V⁻¹, ?_⟩
  rw [hV, mul_left_comm, PowerSeries.inv_mul_cancel V (by rw [h1]; exact one_ne_zero), mul_one]

lemma deriv_E : derivative ℚ (rescale (-1 : ℚ) (exp ℚ)) = - rescale (-1 : ℚ) (exp ℚ) := by
  ext n
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [coeff_derivative, map_neg, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, eq_ratCast, Rat.cast_id]
  field_simp
  ring

lemma base (Td : PowerSeries ℚ) (h : Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) (n : ℕ) :
    coeff (n + 1) (rescale (-1 : ℚ) (exp ℚ) * Td ^ (n + 2)) = 0 := by
  have hd := congrArg (derivative ℚ) h
  rw [Derivation.leibniz, map_sub, deriv_E, Derivation.map_one_eq_zero, derivative_X] at hd
  simp only [smul_eq_mul] at hd
  set E := rescale (-1 : ℚ) (exp ℚ)
  have hp : derivative ℚ (Td ^ (n + 1)) = ((n : PowerSeries ℚ) + 1) * (Td ^ n * derivative ℚ Td) := by
    rw [Derivation.leibniz_pow]
    simp [nsmul_eq_mul]
  have key : ((n : PowerSeries ℚ) + 1) * (E * Td ^ (n + 2)) =
      ((n : PowerSeries ℚ) + 1) * Td ^ (n + 1) - X * derivative ℚ (Td ^ (n + 1)) := by
    rw [hp]
    linear_combination ((n : PowerSeries ℚ) + 1) * Td ^ (n + 1) * hd
      - ((n : PowerSeries ℚ) + 1) * Td ^ n * derivative ℚ Td * h
  have hc : ((n : PowerSeries ℚ) + 1) = C ((n : ℚ) + 1) := by simp
  have k2 := congrArg (coeff (n + 1)) key
  rw [map_sub, hc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at k2
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have k3 : ((n : ℚ) + 1) * coeff (n + 1) (E * Td ^ (n + 2)) = 0 := by rw [k2]; ring
  exact (mul_eq_zero.mp k3).resolve_left this

lemma step (Td : PowerSeries ℚ) (h : Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) (n : ℕ) (d : ℚ) :
    coeff (n + 1) (rescale (d + 1) (exp ℚ) * Td ^ (n + 2)) =
    coeff (n + 1) (rescale d (exp ℚ) * Td ^ (n + 2)) +
      coeff n (rescale (d + 1) (exp ℚ) * Td ^ (n + 1)) := by
  have hE : rescale (d + 1) (exp ℚ) * rescale (-1 : ℚ) (exp ℚ) = rescale d (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]; congr 2; ring
  rw [← coeff_succ_X_mul n, ← map_add]
  congr 1
  rw [← hE]
  linear_combination (rescale (d + 1) (exp ℚ) * Td ^ (n + 1)) * h

lemma hrr (Td : PowerSeries ℚ) (h : Td * (1 - rescale (-1 : ℚ) (exp ℚ)) = X) (n : ℕ) :
    ∀ d : ℤ, coeff n (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1)) = Ring.choose ((d : ℚ) + n) n := by
  induction n with
  | zero =>
    intro d
    have h1 : coeff 0 Td = 1 := by
      have := congrArg (coeff 1) h
      rw [coeff_mul] at this
      simpa [Finset.antidiagonal, coeff_rescale, coeff_exp, coeff_one, coeff_X,
        Finset.Nat.antidiagonal_succ] using this
    rw [zero_add, pow_one, Ring.choose_zero_right, coeff_mul]
    simp only [coeff_zero_eq_constantCoeff] at h1
    simp [h1]
  | succ n ih =>
    have pas : ∀ k : ℤ, Ring.choose (((k + 1 : ℤ) : ℚ) + ((n + 1 : ℕ) : ℚ)) (n + 1) =
        Ring.choose ((k : ℚ) + ((n + 1 : ℕ) : ℚ)) (n + 1) +
        Ring.choose (((k + 1 : ℤ) : ℚ) + n) n := by
      intro k
      have e1 : ((k + 1 : ℤ) : ℚ) + ((n + 1 : ℕ) : ℚ) = ((k : ℚ) + ((n + 1 : ℕ) : ℚ)) + 1 := by
        push_cast; ring
      have e2 : ((k + 1 : ℤ) : ℚ) + n = (k : ℚ) + ((n + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [e1, e2, Ring.choose_succ_succ, add_comm]
    have st : ∀ k : ℤ, coeff (n + 1) (rescale ((k + 1 : ℤ) : ℚ) (exp ℚ) * Td ^ (n + 1 + 1)) =
        coeff (n + 1) (rescale (k : ℚ) (exp ℚ) * Td ^ (n + 1 + 1)) +
        Ring.choose (((k + 1 : ℤ) : ℚ) + n) n := by
      intro k
      rw [← ih (k + 1)]
      have := step Td h n k
      push_cast
      exact this
    have b : coeff (n + 1) (rescale ((-1 : ℤ) : ℚ) (exp ℚ) * Td ^ (n + 1 + 1)) =
        Ring.choose (((-1 : ℤ) : ℚ) + ((n + 1 : ℕ) : ℚ)) (n + 1) := by
      have e : (((-1 : ℤ) : ℚ) + ((n + 1 : ℕ) : ℚ)) = (n : ℚ) := by push_cast; ring
      rw [e, Ring.choose_natCast, Nat.choose_succ_self]
      have := base Td h n
      push_cast
      exact this
    have up : ∀ m : ℕ, ∀ d : ℤ, (d = -1 + m ∨ d = -1 - m) →
        coeff (n + 1) (rescale (d : ℚ) (exp ℚ) * Td ^ (n + 1 + 1)) =
        Ring.choose ((d : ℚ) + ((n + 1 : ℕ) : ℚ)) (n + 1) := by
      intro m
      induction m with
      | zero =>
        intro d hd
        obtain rfl : d = -1 := by omega
        exact b
      | succ m im =>
        rintro d (hd | hd)
        · have s := st (d - 1)
          have p := pas (d - 1)
          have i := im (d - 1) (by omega)
          rw [sub_add_cancel] at s p
          linarith
        · have s := st d
          have p := pas d
          have i := im (d + 1) (by omega)
          linarith
    intro d
    exact up (d + 1).natAbs d (by omega)

end OMA_Helpers

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_413474.main := by
  obtain ⟨Td, h⟩ := OMA_Helpers.exists_td
  refine ⟨Td, h, fun n d => OMA_Helpers.hrr Td h n d, fun n d => ?_⟩
  have := OMA_Helpers.hrr Td h n (d : ℤ)
  rw [Int.cast_natCast] at this
  rw [this, ← Nat.cast_add, Ring.choose_natCast, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  rw [show n + 1 + d - 1 = d + n by omega]
  exact Nat.choose_symm_add
