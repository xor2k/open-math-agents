import OMAStatements.S_mo_210155
import Mathlib

namespace OMA.P_mo_210155

open OMA.S_mo_210155

end OMA.P_mo_210155

open OMA.P_mo_210155 OMA.S_mo_210155 in
theorem OMA.solution : type_of% @OMA.S_mo_210155.main := by
  intro I c s s₁ s₂ m Z N k
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have harg : Complex.I * ((I + 2 * Real.pi * (s : ℝ) : ℝ) : ℂ) =
        Complex.I * (I : ℂ) + (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [framingPhase]
  · unfold framingPhase
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [norm_mul, framingPhase]
    have hnorm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (c : ℂ) / 24))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (c : ℂ) / 24) =
          (((2 * Real.pi * ((s : ℝ) * c / 24) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, one_mul]
  · unfold framingPhase
    rw [Complex.ofReal_intCast]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((s + 24 : ℤ) : ℂ) * (m : ℂ) / 24) =
        2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (m : ℂ) / 24) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold framingPhase
    rw [Complex.ofReal_intCast, ← Complex.exp_nat_mul]
    have harg : ((24 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℤ) : ℂ) * (m : ℂ) / 24)) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · unfold framingPhase
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨q, hq⟩
      have h1 : (s : ℂ) / 24 = (q : ℂ) := by
        simp only [Complex.ofReal_one, mul_one] at hq
        have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((s : ℂ) / 24) =
            (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
          linear_combination hq
        have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
        have heq := mul_left_cancel₀ hne hmul
        simpa using heq
      have h2 : (s : ℂ) = ((24 * q : ℤ) : ℂ) := by
        push_cast; linear_combination 24 * h1
      have h3 : s = 24 * q := by exact_mod_cast h2
      exact ⟨q, h3⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by push_cast; ring⟩
  · refine ⟨by unfold sugawaraC; norm_num, by unfold sugawaraC; norm_num,
      by unfold sugawaraC; norm_num⟩
  · intro hN
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < (k : ℝ) + (N : ℝ) := by linarith
    have hd : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
    unfold sugawaraC
    constructor
    · exact div_nonneg (mul_nonneg hkr (le_of_lt hd)) (le_of_lt hden)
    · rw [div_lt_iff₀ hden]; nlinarith
  · intro hN hk
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : (k : ℝ) + (N : ℝ) ≠ 0 := by linarith
    unfold sugawaraC
    rw [show (N : ℝ) + (k : ℝ) = (k : ℝ) + (N : ℝ) by ring]
    field_simp [hden]; ring
  · rw [ZMod.addOrderOf_one]
