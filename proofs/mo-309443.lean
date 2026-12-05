import OMAStatements.S_mo_309443

open OMA.S_mo_309443 (shears)

theorem OMA.solution : type_of% @OMA.S_mo_309443.main := by
  intro H _ _ ι hι
  rintro ⟨A, hA⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖A‖ 1)
  -- The cosine mode of frequency n is a smooth periodic shear.
  let f : shears := ⟨fun x => Real.cos ((n : ℝ) * x), by
    refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), ?_⟩
    intro x
    change Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x)
    rw [mul_add, Real.cos_add_nat_mul_two_pi]⟩
  have hf : f ≠ 0 := by
    intro h
    have hzero := congrArg (fun v : shears => (v : ℝ → ℝ) 0) h
    change Real.cos ((n : ℝ) * 0) = 0 at hzero
    simp at hzero
  have hιf : ι f ≠ 0 := by
    intro h
    exact hf (hι (h.trans (map_zero ι).symm))
  have hlinear (x : ℝ) : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x :=
    hasDerivAt_const_mul _
  have hfirst : deriv (f : ℝ → ℝ) = fun x => -(n : ℝ) * Real.sin ((n : ℝ) * x) := by
    funext x
    change deriv (fun y : ℝ => Real.cos ((n : ℝ) * y)) x = _
    rw [(hlinear x).cos.deriv]
    ring
  -- A must act on the image of the mode by its second-derivative eigenvalue.
  have heigen : A (ι f) = (-((n : ℝ) ^ 2)) • ι f := by
    rw [← map_smul]
    apply hA
    rw [hfirst]
    funext x
    change -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x) =
      deriv (fun y : ℝ => -(n : ℝ) * Real.sin ((n : ℝ) * y)) x
    rw [((hlinear x).sin.const_mul (-(n : ℝ))).deriv]
    ring
  have hbound := A.le_opNorm (ι f)
  rw [heigen, norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)] at hbound
  have hsquare : (n : ℝ) ^ 2 ≤ ‖A‖ := le_of_mul_le_mul_right hbound (norm_pos_iff.mpr hιf)
  have hone : 1 ≤ (n : ℝ) := (le_max_right ‖A‖ 1).trans hn.le
  have hlarge : ‖A‖ < (n : ℝ) := (le_max_left ‖A‖ 1).trans_lt hn
  exact hlarge.not_ge ((le_self_pow₀ hone (by decide : (2 : ℕ) ≠ 0)).trans hsquare)
