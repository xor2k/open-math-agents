import OMAStatements.S_mo_374386
open OMA.S_mo_374386

theorem OMA.solution : type_of% @OMA.S_mo_374386.main := by
  intro n r hr
  refine ⟨?_, ?_, ?_⟩
  · intro L
    induction L using Projectivization.ind
    rename_i x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha : 0 < r / ‖x‖ := div_pos hr hnx
    let a : ℂ := (r / ‖x‖ : ℝ)
    have hnorm : ‖a • x‖ = r := by
      rw [norm_smul]
      change ‖((r / ‖x‖ : ℝ) : ℂ)‖ * ‖x‖ = r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_mul_cancel₀ _ hnx.ne']
    have hy : a • x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact hr.ne' hnorm.symm
    exact ⟨a • x, hy, hnorm, (Projectivization.mk_eq_mk_iff' ℂ _ _ hy hx).mpr ⟨a, rfl⟩⟩
  · intro z w hz hw hzr hwr
    rw [Projectivization.mk_eq_mk_iff' ℂ z w hz hw]
    constructor
    · rintro ⟨c, hc⟩
      have hprod : ‖c‖ * r = r := by
        simpa [norm_smul, hzr, hwr] using congrArg norm hc
      have hcn : ‖c‖ = 1 := by
        have hmul : (‖c‖ - 1) * r = 0 := by rw [sub_mul, one_mul, hprod, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr.ne')
      refine ⟨c.arg, ?_⟩
      have hexp : Complex.exp ((c.arg : ℂ) * Complex.I) = c := by
        simpa [hcn] using Complex.norm_mul_exp_arg_mul_I c
      rwa [hexp]
    · rintro ⟨t, ht⟩
      exact ⟨_, ht⟩
  · intro z u v hz hu hv
    have huz : (inner ℂ u z).re = 0 := by
      have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) u z)
      change (inner ℂ z u).re = (inner ℂ u z).re at h
      exact h.symm.trans hu
    have huv : (inner ℂ u z * inner ℂ z v).im = 0 := by
      simp [Complex.mul_im, huz, hv]
    rw [fs, hz, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.sub_im,
      Complex.div_ofReal_im, Complex.div_ofReal_im, huv, zero_div, sub_zero]
    field_simp
