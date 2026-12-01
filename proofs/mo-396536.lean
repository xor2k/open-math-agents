import OMAStatements.S_mo_396536

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_396536.main := by
  intro p hp
  rintro ⟨C, hC⟩
  have hpReal : 1 < (p : ℝ) := by exact_mod_cast hp
  have hpPos : 0 < (p : ℝ) := zero_lt_one.trans hpReal
  have hpENN : (p : ENNReal) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans hp).ne'
  have hid : MemLp (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal p
  let k := lpNorm (id : ℝ → ℝ) (p : ENNReal) (gaussianReal 0 1)
  have hk : 0 < k := by
    refine lt_of_le_of_ne lpNorm_nonneg ?_
    intro hkZero
    have hzero := (lpNorm_eq_zero hid hpENN).mp hkZero.symm
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    obtain ⟨x, hx, hxNe⟩ := (hzero.and ((gaussianReal 0 1).ae_ne 0)).exists
    exact hxNe hx
  -- The constant integrand has derivative zero and Gaussian divergence `x ↦ x * a`.
  have hscale (a : ℝ) (ha : 0 < a) : k ≤ C * a ^ ((p : ℝ) - 1) := by
    have hderiv : deriv (fun _ : ℝ => a) = fun _ => 0 := deriv_const' a
    have hdiv : (fun x : ℝ => x * a - deriv (fun _ : ℝ => a) x) = a • (id : ℝ → ℝ) := by
      funext x
      simp [hderiv, mul_comm]
    have h := hC (fun _ => a) contDiff_const (memLp_const a)
      (hderiv.symm ▸ memLp_const 0) (hdiv.symm ▸ hid.const_smul a)
    rw [hdiv, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha.le, hderiv] at h
    have hbound : a * k ≤ C * a ^ (p : ℝ) := by
      simpa [Real.norm_of_nonneg ha.le, Real.zero_rpow hpPos.ne'] using h
    have hpow := Real.rpow_add_one ha.ne' ((p : ℝ) - 1)
    rw [sub_add_cancel] at hpow
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * k ≤ C * a ^ (p : ℝ) := hbound
      _ = a * (C * a ^ ((p : ℝ) - 1)) := by
        rw [hpow]
        ring
  have hCPos : 0 < C := hk.trans_le (by simpa using hscale 1 zero_lt_one)
  let b := k / (2 * C)
  have hb : 0 < b := div_pos hk (mul_pos zero_lt_two hCPos)
  let a := b ^ ((p : ℝ) - 1)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hb _
  have hpow : a ^ ((p : ℝ) - 1) = b :=
    Real.rpow_inv_rpow hb.le (sub_pos.mpr hpReal).ne'
  have h := hscale a ha
  rw [hpow] at h
  have hhalf : C * b = k / 2 := by
    dsimp [b]
    field_simp
  rw [hhalf] at h
  linarith
