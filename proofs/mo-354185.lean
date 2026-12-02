import OMAStatements.S_mo_354185

open OMA.S_mo_354185

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V pair zeroDual f x₀ hzero hmin
  have hconj_zero : fenchelConjugate pair f zeroDual = ((-f x₀ : ℝ) : EReal) := by
    unfold fenchelConjugate
    simp only [hzero, zero_sub]
    exact le_antisymm
      (iSup_le fun x => EReal.coe_le_coe (neg_le_neg (hmin x)))
      (le_iSup (fun x => ((-f x : ℝ) : EReal)) x₀)
  apply le_antisymm
  · refine (iInf_le (fenchelBiconjugate pair f) x₀).trans (iSup_le fun w => ?_)
    have hterm : ((pair x₀ w - f x₀ : ℝ) : EReal) ≤ fenchelConjugate pair f w :=
      le_iSup (fun x => ((pair x w - f x : ℝ) : EReal)) x₀
    simpa only [← EReal.coe_sub, sub_sub_cancel] using
      EReal.sub_le_sub (le_refl ((pair x₀ w : ℝ) : EReal)) hterm
  · refine le_iInf fun x => le_trans ?_ (le_iSup _ zeroDual)
    rw [hconj_zero, ← EReal.coe_sub, hzero, zero_sub, neg_neg]
