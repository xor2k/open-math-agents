import OMAStatements.S_mo_280886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280886.main := by
  constructor
  · intro q α β w w₁ w₂ k hq hα hβ
    have hmul_conj : α * star α = ((q ^ w₁ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
      congr 1
      calc (q ^ ((w₁ : ℝ) / 2)) ^ 2 = (q ^ ((w₁ : ℝ) / 2)) ^ (2 : ℝ) := by norm_cast
        _ = q ^ (((w₁ : ℝ) / 2) * 2) := (Real.rpow_mul hq.le _ _).symm
        _ = q ^ (w₁ : ℝ) := by ring_nf
        _ = q ^ w₁ := Real.rpow_intCast q w₁
    refine ⟨hmul_conj, ?_, ?_, ?_, fun hw ↦ hw ▸ hmul_conj⟩
    · rw [norm_mul, hα, hβ, ← Real.rpow_add hq]
      congr 1; push_cast; ring
    · rw [norm_inv, hα, ← Real.rpow_neg hq.le]
      congr 1; push_cast; ring
    · rw [norm_mul, hα, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq.le _),
        ← Real.rpow_intCast q (-k), ← Real.rpow_add hq]
      congr 1; push_cast; ring
  · intro p a α hp hhasse hroot
    have hsq : α.re ^ 2 + α.im ^ 2 = p := by
      have hre := congrArg Complex.re hroot
      have him := congrArg Complex.im hroot
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.zero_im] at hre him
      have him' : (2 * α.re - a) * α.im = 0 := by linarith
      rcases mul_eq_zero.mp him' with hlin | hzero
      · have hre_val : α.re = a / 2 := by linarith
        rw [hre_val] at hre ⊢
        linarith
      · rw [hzero] at hre ⊢
        have hdisc : a ^ 2 - 4 * p ≤ 0 := by
          have ha2 : a ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
            nlinarith [abs_le.mp hhasse, Real.sqrt_nonneg p]
          rw [mul_pow, Real.sq_sqrt hp.le] at ha2
          linarith
        have h0 : (α.re - a / 2) ^ 2 = (a ^ 2 - 4 * p) / 4 := by linarith
        have h1 : α.re = a / 2 := by nlinarith [sq_nonneg (α.re - a / 2)]
        have h2 : a ^ 2 = 4 * p := by nlinarith [sq_nonneg (α.re - a / 2)]
        rw [h1]; linarith
    calc ‖α‖ = Real.sqrt (Complex.normSq α) := by
          rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg α)]
      _ = Real.sqrt (α.re ^ 2 + α.im ^ 2) := by rw [Complex.normSq_apply]; ring_nf
      _ = Real.sqrt p := by rw [hsq]
