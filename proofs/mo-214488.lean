import OMAStatements.S_mo_214488
import Mathlib

open OMA.S_mo_214488

theorem OMA.solution : type_of% @OMA.S_mo_214488.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) SL(2, R) Möbius action preserves H^2 and the Poincaré metric element
    intro a b c d z hdet him
    have hden_ne : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro h0
      have him0 := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him0
      have hc0 : c = 0 := (mul_eq_zero.mp him0).resolve_right him.ne'
      subst hc0
      have hre0 := congr_arg Complex.re h0
      simp at hre0
      subst hre0
      simp at hdet
    have hns_pos : 0 < Complex.normSq ((c : ℂ) * z + (d : ℂ)) := Complex.normSq_pos.mpr hden_ne
    have him_eq : (mobiusR a b c d z).im = z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) := by
      unfold mobiusR
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero]
      have : ((a * z.re + b) * (-(c * z.im)) + a * z.im * (c * z.re + d)) =
          (a * d - b * c) * z.im := by ring
      rw [this, hdet, one_mul, div_eq_mul_inv]
    have him_pos : 0 < (mobiusR a b c d z).im := by rw [him_eq]; exact div_pos him hns_pos
    have hd : HasDerivAt (mobiusR a b c d) (((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ z := by
      unfold mobiusR
      have h1 : HasDerivAt (fun w : ℂ => (a : ℂ) * w + (b : ℂ)) (a : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (a : ℂ)).add_const (b : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => (c : ℂ) * w + (d : ℂ)) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c : ℂ)).add_const (d : ℂ)
      have hq := h1.fun_div h2 hden_ne
      have hv : ((a : ℂ) * ((c : ℂ) * z + (d : ℂ)) - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ)) /
            ((c : ℂ) * z + (d : ℂ)) ^ 2 = (((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ := by
        have hnum : (a : ℂ) * ((c : ℂ) * z + (d : ℂ)) - ((a : ℂ) * z + (b : ℂ)) * (c : ℂ) = 1 := by
          have : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
          linear_combination this
        rw [hnum, one_div]
      rwa [hv] at hq
    have hmet : ‖(((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹‖ / (mobiusR a b c d z).im = 1 / z.im := by
      rw [him_eq, norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq]
      field_simp [hns_pos.ne', him.ne']
    exact ⟨hden_ne, him_eq, him_pos, hd, hmet⟩
  · -- (2) Geodesic axis distance invariance and free cyclic dilation action
    intro lam a b hlam ha hb
    have hd : |Real.log ((lam ^ 2 * b) / (lam ^ 2 * a))| = |Real.log (b / a)| := by
      rw [mul_div_mul_left b a (pow_ne_zero 2 hlam.ne')]
    refine ⟨hd, ?_⟩
    intro hne n y hy
    constructor
    · intro h
      have hpow1 : (lam ^ 2) ^ n = 1 := mul_right_cancel₀ hy.ne' (by linarith)
      have hlog := congr_arg Real.log hpow1
      rw [Real.log_zpow, Real.log_pow, Real.log_one] at hlog
      have hlog_ne : Real.log lam ≠ 0 := fun hl => hne (by
        have := congr_arg Real.exp hl
        simpa [Real.exp_log hlam] using this)
      have hn0 : (n : ℝ) = 0 := by
        have : (n : ℝ) * (2 * Real.log lam) = 0 := by push_cast at hlog; linarith
        exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (by norm_num) hlog_ne)
      exact_mod_cast hn0
    · rintro rfl; simp
  · -- (3) Algebraic incompressibility / deck-lift injectivity criterion
    intro G H X _ _ _ φ x0
    refine ⟨by rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; rfl, fun hfree hinj g1 g2 heq => ?_⟩
    have heq' : φ g1 • x0 = φ g2 • x0 := heq
    have h1 : ((φ g2)⁻¹ * φ g1) • x0 = x0 := by
      rw [mul_smul, heq', ← mul_smul, inv_mul_cancel, one_smul]
    have h2 : φ (g2⁻¹ * g1) = 1 := by
      rw [map_mul, map_inv]; exact hfree _ h1
    have h3 : g2⁻¹ * g1 = 1 := hinj (by rwa [map_one])
    exact eq_of_inv_mul_eq_one h3 |>.symm
