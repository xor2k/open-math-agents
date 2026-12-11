import OMAStatements.S_mo_251786

open InnerProductSpace

namespace OMA.ToeplitzAux

private theorem compact_rankOne {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) : IsCompactOperator (rankOne ℂ a b) := by
  rw [rankOne_def']
  have hc : IsCompactOperator (id : ℂ → ℂ) := isCompactOperator_id
  exact (hc.comp_clm (innerSL ℂ b)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ a)

private theorem diagonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (u : E) :
    star (inner ℂ u (A u)) = inner ℂ u (A u) := by
  calc
    star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
    _ = inner ℂ u (A u) := by
      simpa only [ContinuousLinearMap.isSelfAdjoint_iff'.mp hA] using
        (ContinuousLinearMap.adjoint_inner_right A u u).symm

end OMA.ToeplitzAux

open OMA.ToeplitzAux

theorem OMA.solution : type_of% @OMA.S_mo_251786.main := by
  intro E Q _ _ _ _ q hq S _ e H hH x hx
  constructor
  · rw [hx, ← StarSubalgebra.spectrum_eq, ← AlgEquiv.spectrum_eq e]
    exact ContinuousMap.spectrum_eq_range (e x)
  intro u w hu
  constructor
  · rintro ⟨B, _, hB, rfl⟩
    exact diagonal hB u
  · intro hw
    let d := w - H u
    have hd : star (inner ℂ u d) = inner ℂ u d := by
      simp only [d, inner_sub_right, star_sub, hw, diagonal hH u]
    have hdu : inner ℂ d u = inner ℂ u d :=
      (inner_conj_symm d u).symm.trans hd
    have huu : inner ℂ u u = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hu]
    let K := rankOne ℂ d u + rankOne ℂ u d - inner ℂ u d • rankOne ℂ u u
    have hK : IsSelfAdjoint K := by
      dsimp only [K, IsSelfAdjoint]
      rw [star_sub, star_add, star_smul, hd]
      simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
        add_comm (rankOne ℂ u d)]
    have hk0 : q K = 0 := by
      simp only [K, map_sub, map_add, map_smul,
        (hq _).mpr (compact_rankOne d u), (hq _).mpr (compact_rankOne u d),
        (hq _).mpr (compact_rankOne u u), smul_zero, add_zero, sub_zero]
    refine ⟨H + K, ?_, hH.add hK, ?_⟩
    · simp [hk0]
    · simp only [K, add_apply, sub_apply,
        smul_apply, rankOne_apply, huu, hdu, one_smul,
        add_sub_cancel_right, d]
      abel
