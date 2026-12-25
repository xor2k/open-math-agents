import OMAStatements.S_mo_142135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142135.main := by
  refine ⟨fun m ↦ ⟨by ring, ⟨m, by ring⟩⟩, by norm_num, ?_⟩
  dsimp only
  let ζ : ℂ := Complex.exp (Complex.I * Real.pi / 12)
  have h24 : ζ ^ 24 = 1 := by
    change Complex.exp (Complex.I * Real.pi / 12) ^ 24 = 1
    rw [← Complex.exp_nat_mul]
    rw [show (24 : ℕ) * (Complex.I * Real.pi / 12) = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have h12 : ζ ^ 12 = -1 := by
    change Complex.exp (Complex.I * Real.pi / 12) ^ 12 = -1
    rw [← Complex.exp_nat_mul]
    rw [show (12 : ℕ) * (Complex.I * Real.pi / 12) = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hne : ∀ n : ℕ, 0 < n → n < 24 → ζ ^ n ≠ 1 := fun n hpos hlt heq ↦ by
    change Complex.exp (Complex.I * Real.pi / 12) ^ n = 1 at heq
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hq : (n : ℂ) = 24 * (k : ℂ) := by
      have h1 : (n : ℂ) * (Complex.I * Real.pi / 12) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have h2 : ((n : ℂ) - 24 * (k : ℂ)) * (Complex.I * Real.pi / 12) = 0 := by
        linear_combination h1
      have hnz : Complex.I * Real.pi / 12 ≠ 0 := by
        exact div_ne_zero (mul_ne_zero hI hpi) (by norm_num)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hnz)
    have hz : (n : ℤ) = 24 * k := by exact_mod_cast hq
    omega
  have hord : orderOf ζ = 24 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) h24 fun p hp hpd ↦ ?_
    have hlt : 24 / p < 24 := Nat.div_lt_self (by decide) hp.one_lt
    have hpos : 0 < 24 / p := Nat.div_pos (Nat.le_of_dvd (by decide) hpd) hp.pos
    exact hne (24 / p) hpos hlt
  exact ⟨h24, h12, hne, hord⟩
