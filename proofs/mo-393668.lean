import OMAStatements.S_mo_393668

/-!
Source: https://mathoverflow.net/questions/393668
Credit: @Kay0k1

Critical-line phase decomposition explaining the oscillatory pattern of
Im(L(13 + i*t)) for a modular L-function whose completed function
Lambda(s) = G(s) * L(s) satisfies the functional equation Lambda(26 - s) = Lambda(s)
and Schwarz symmetry conj(Lambda(s)) = Lambda(conj s).

More generally, for any critical line Re(s) = c (with c = 13 for weight 26,
c = 11 for weight 22, c = 10 for weight 20):
1. Lambda(c + t*I) is purely real.
2. Writing G(c + t*I) = r * exp(I * theta) with r > 0, the imaginary part of L
   on the critical line decomposes as Im(L(c + t*I)) = -Z * sin(theta),
   where Z = Re(Lambda(c + t*I)) / r is the real Hardy-type amplitude.
3. Consequently |Im(L(c + t*I))| <= |Z|, and the zeros of Im(L(c + t*I))
   are precisely the zeros of Z together with the phase nodes sin(theta) = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_393668.main := by
  intro c t r θ G L hr hfe hsch hG
  dsimp only
  set s : ℂ := c + t * Complex.I
  set lam : ℂ := G s * L s
  have hconj_s : starRingEnd ℂ s = 2 * c - s := by
    apply Complex.ext <;> simp [s] <;> ring
  have hconj_lam : starRingEnd ℂ lam = lam := by
    change starRingEnd ℂ (G s * L s) = G s * L s
    rw [hsch s, hconj_s, hfe s]
  have him : lam.im = 0 := Complex.conj_eq_iff_im.mp hconj_lam
  have hlam_real : lam = (lam.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hL : L s = ((lam.re / r : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) := by
    have hmul : (r : ℂ) * Complex.exp (θ * Complex.I) * L s = (lam.re : ℂ) := by
      rw [← hG]
      exact hlam_real
    have hexp : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc L s
        = (r : ℂ)⁻¹ * (r : ℂ) * (Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I)) * L s := by
            rw [inv_mul_cancel₀ hr_ne, mul_comm (Complex.exp (-(θ * Complex.I))), hexp, one_mul, one_mul]
      _ = ((r : ℂ)⁻¹ * Complex.exp (-(θ * Complex.I))) * ((r : ℂ) * Complex.exp (θ * Complex.I) * L s) := by
            ring
      _ = ((r : ℂ)⁻¹ * Complex.exp (-(θ * Complex.I))) * (lam.re : ℂ) := by rw [hmul]
      _ = ((lam.re / r : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) := by
            push_cast
            ring
  have hLim : (L s).im = -(lam.re / r) * Real.sin θ := by
    rw [hL, show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
               Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
               Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
               Real.sin_neg]
    ring
  refine ⟨him, hLim, ?_, ?_⟩
  · rw [hLim, abs_mul, abs_neg]
    calc |lam.re / r| * |Real.sin θ|
        ≤ |lam.re / r| * 1 := by
            gcongr
            exact Real.abs_sin_le_one θ
      _ = |lam.re / r| := mul_one _
  · rw [hLim, mul_eq_zero, neg_eq_zero]
