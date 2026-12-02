import OMAStatements.S_mo_378716

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro E _ _ L Λ d dStar D DStar η hL hd hD hComm hK hηd hηdStar hCurv
  have hdΛ : d (Λ η) = Complex.I • DStar η := by
    have h := hK η
    rwa [hηd, map_zero, zero_sub, neg_smul, neg_inj] at h
  have hscale_pos : 0 < 2 * Real.pi := by positivity
  have hscale_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast hscale_pos.ne'
  have hScaledCurv : (2 * (Real.pi : ℂ)) • L (Λ η) =
      Complex.I • (D (d (Λ η)) + d (D (Λ η))) := by
    rw [hCurv, smul_smul, mul_div_cancel₀ _ hscale_ne]
  -- Pair the curvature identity with η and use the adjoint relations.
  have hEnergy : (2 * (Real.pi : ℂ)) * ⟪Λ η, Λ η⟫_ℂ =
      -⟪DStar η, DStar η⟫_ℂ := by
    calc
      _ = ⟪η, (2 * (Real.pi : ℂ)) • L (Λ η)⟫_ℂ := by rw [inner_smul_right, hL]
      _ = _ := by
        rw [hScaledCurv, inner_smul_right, inner_add_right, hdΛ, map_smul,
          inner_smul_right, hD, hd, hηdStar, inner_zero_left, add_zero,
          ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hNorm : (2 * Real.pi) * ‖Λ η‖ ^ 2 = -‖DStar η‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [inner_self_eq_norm_sq_to_K] using! hEnergy
  have hΛη : Λ η = 0 := by
    by_contra hne
    have hpos := mul_pos hscale_pos (pow_pos (norm_pos_iff.mpr hne) 2)
    rw [hNorm] at hpos
    exact (neg_nonpos.mpr (sq_nonneg _)).not_gt hpos
  have hDStarη : DStar η = 0 := by
    have hsmul : Complex.I • DStar η = 0 := by
      simpa only [hΛη, map_zero] using hdΛ.symm
    exact (smul_eq_zero.mp hsmul).resolve_left Complex.I_ne_zero
  -- Taking the adjoint of the commutator conjugates its scalar coefficient.
  have hdAdj (x y : E) : ⟪x, dStar y⟫_ℂ = ⟪d x, y⟫_ℂ := by
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (hd y x)).symm
  have hAdjoint (x : E) : dStar (L x) - L (dStar x) = Complex.I • D x := by
    apply ext_inner_left ℂ
    intro y
    calc
      ⟪y, dStar (L x) - L (dStar x)⟫_ℂ = ⟪Λ (d y) - d (Λ y), x⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, hdAdj y (L x), hL (d y) x,
          hL y (dStar x), hdAdj (Λ y) x]
      _ = _ := by
        rw [hK, inner_smul_left, starRingEnd_apply, star_neg, Complex.star_def,
          Complex.conj_I, neg_neg, ← hD, inner_smul_right]
  have hLη : dStar (L η) = Complex.I • D η := by
    simpa only [hηdStar, map_zero, sub_zero] using hAdjoint η
  refine ⟨hΛη, hDStarη, ?_⟩
  simp only [hLη, map_smul, hComm, hηd, map_zero, add_zero, zero_add]
