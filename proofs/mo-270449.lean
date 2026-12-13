import OMAStatements.S_mo_270449

namespace OMA.S_mo_270449.Private

private lemma areaSq_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : 0 ≤ areaSq x y := by
  unfold areaSq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_nonneg, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

end OMA.S_mo_270449.Private

theorem OMA.solution : type_of% @OMA.S_mo_270449.main := by
  intro TP TF V _ _ _ _ _ _ R_P R_F X Y vBracket hX hY hXY
  have hprodArea : OMA.S_mo_270449.prodAreaSq X Y = 1 := by
    unfold OMA.S_mo_270449.prodAreaSq
    rw [hX, hY, hXY]
    norm_num
  have hX_inner : inner ℝ X.1 X.1 + inner ℝ X.2 X.2 = 1 := hX
  have hY_inner : inner ℝ Y.1 Y.1 + inner ℝ Y.2 Y.2 = 1 := hY
  have hX1_nn : 0 ≤ inner ℝ X.1 X.1 := by rw [real_inner_self_eq_norm_sq]; positivity
  have hX2_nn : 0 ≤ inner ℝ X.2 X.2 := by rw [real_inner_self_eq_norm_sq]; positivity
  have hY1_nn : 0 ≤ inner ℝ Y.1 Y.1 := by rw [real_inner_self_eq_norm_sq]; positivity
  have hY2_nn : 0 ≤ inner ℝ Y.2 Y.2 := by rw [real_inner_self_eq_norm_sq]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.S_mo_270449.Private.areaSq_nonneg X.1 Y.1, ?_,
      OMA.S_mo_270449.Private.areaSq_nonneg X.2 Y.2, ?_⟩
    · unfold OMA.S_mo_270449.areaSq
      nlinarith [sq_nonneg (inner ℝ X.1 Y.1)]
    · unfold OMA.S_mo_270449.areaSq
      nlinarith [sq_nonneg (inner ℝ X.2 Y.2)]
  · intro hA1 hA2
    unfold OMA.S_mo_270449.assocSecCurv OMA.S_mo_270449.secCurv
    rw [hprodArea, div_one, mul_div_cancel₀ _ hA1, mul_div_cancel₀ _ hA2]
  · intro hRF hA1
    have h_eq : OMA.S_mo_270449.assocSecCurv R_P R_F X Y vBracket =
        OMA.S_mo_270449.areaSq X.1 Y.1 * OMA.S_mo_270449.secCurv R_P X.1 Y.1 +
        (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by
      unfold OMA.S_mo_270449.assocSecCurv OMA.S_mo_270449.secCurv
      rw [hprodArea, div_one, hRF, add_zero, mul_div_cancel₀ _ hA1]
    refine ⟨h_eq, ?_⟩
    rw [h_eq]
    linarith [sq_nonneg ‖vBracket‖]
  · intro hX2 hY2 hRF0
    have hX1_one : inner ℝ X.1 X.1 = 1 := by
      simpa [OMA.S_mo_270449.prodInner, hX2] using hX
    have hY1_one : inner ℝ Y.1 Y.1 = 1 := by
      simpa [OMA.S_mo_270449.prodInner, hY2] using hY
    have hXY1_zero : inner ℝ X.1 Y.1 = 0 := by
      simpa [OMA.S_mo_270449.prodInner, hX2, hY2] using hXY
    have hA1 : OMA.S_mo_270449.areaSq X.1 Y.1 = 1 := by
      unfold OMA.S_mo_270449.areaSq
      rw [hX1_one, hY1_one, hXY1_zero]
      norm_num
    have h_eq : OMA.S_mo_270449.assocSecCurv R_P R_F X Y vBracket =
        OMA.S_mo_270449.secCurv R_P X.1 Y.1 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 := by
      unfold OMA.S_mo_270449.assocSecCurv OMA.S_mo_270449.secCurv
      rw [hprodArea, hA1, hX2, hY2, hRF0]
      ring
    refine ⟨hA1, h_eq, ?_, ?_⟩
    · rw [h_eq]
      linarith [sq_nonneg ‖vBracket‖]
    · rw [h_eq, lt_add_iff_pos_right]
      constructor
      · intro hpos hzero
        subst hzero
        simp at hpos
      · intro hne
        have : 0 < ‖vBracket‖ := norm_pos_iff.mpr hne
        positivity
