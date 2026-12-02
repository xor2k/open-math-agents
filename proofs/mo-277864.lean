import OMAStatements.S_mo_277864
import Mathlib.Algebra.Field.GeomSum

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  let ω := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  let angle (m : ℕ) : ℝ := Real.pi * m * k / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hsin : 0 < Real.sin (angle 1) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [angle]
      positivity
    · simpa [angle, div_lt_iff₀ hn] using mul_lt_mul_of_pos_left hkn' Real.pi_pos
  have hpow (m : ℕ) : (ω ^ k) ^ m = Complex.exp (Complex.I * (↑(2 * angle m) : ℂ)) := by
    rw [← pow_mul, show k * m = m * k from Nat.mul_comm k m]
    dsimp [ω, angle]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm (m : ℕ) : ‖(ω ^ k) ^ m - 1‖ = 2 * |Real.sin (angle m)| := by
    rw [hpow, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * angle m / 2 = angle m by ring, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have hden : ‖ω ^ k - 1‖ = 2 * |Real.sin (angle 1)| := by
    simpa only [pow_one] using hnorm 1
  have hroot : ω ^ k ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero, abs_of_pos hsin] at hden
    linarith
  change ‖∑ j ∈ Finset.range ℓ, ω ^ (j * k)‖ ^ 2 =
    (Real.sin (angle ℓ) / Real.sin (Real.pi * k / n)) ^ 2
  have hangle : angle 1 = Real.pi * k / n := by simp [angle]
  rw [← hangle]
  simp_rw [Nat.mul_comm _ k, pow_mul]
  rw [geom_sum_eq hroot, Complex.norm_div, hnorm, hden,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← abs_div, sq_abs]
