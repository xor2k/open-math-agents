import OMAStatements.S_mo_207945

open OMA.S_mo_207945
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  refine ⟨contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, hasDerivAt_const _ _⟩
    · intro x y
      change ⟪a • x, y⟫_ℂ = ⟪x, a • y⟫_ℂ
      rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    · intro x hx
      change 0 < (⟪x, a • x⟫_ℂ).re
      rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
      exact mul_pos ha (pow_pos (norm_pos_iff.mpr hx) _)
  · simp [evolution]
  · intro t
    have h := (((hasDerivAt_id' t).const_mul (-a)).exp).smul_const
      (ContinuousLinearMap.id ℂ CircleL2)
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro x
    change -(a • (Real.exp (-a * t) • x)) = (Real.exp (-a * t) * (-a * 1)) • x
    rw [mul_one, mul_comm (Real.exp _) (-a), mul_smul, neg_smul]
  · intro t _ h
    obtain ⟨C, hC⟩ := h
    obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a * t))
    letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let j : Fin n → ℤ := fun i => i.val
    have hj : Function.Injective j := by
      intro i k h
      exact Fin.ext (Int.ofNat_injective h)
    have he := (orthonormal_fourier (T := 1)).comp j hj
    have bound := hC n _ _ he he
    apply (not_le_of_gt ((div_lt_iff₀ (Real.exp_pos _)).mp hn))
    let e : Fin n → CircleL2 := fourierLp 2 ∘ j
    have diag (i : Fin n) : ‖⟪e i, evolution a t (e i)⟫_ℂ‖ = Real.exp (-a * t) := by
      change ‖⟪e i, Real.exp (-a * t) • e i⟫_ℂ‖ = _
      have hi : ‖e i‖ = 1 := he.1 i
      rw [inner_smul_right_eq_smul, norm_smul, inner_self_eq_norm_sq_to_K, hi,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp
    change (∑ i, ‖⟪e i, evolution a t (e i)⟫_ℂ‖) ≤ C at bound
    simpa only [diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using bound
