import OMAStatements.S_mo_221751

open Matrix OMA.S_mo_221751

private theorem strict_lower_bound (a b : ℝ) (h : feasible a b) :
    1 / 2 < entryNorm (residual a b) := by
  let M := S + perturbation a b
  let P := S * M⁻¹
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp h.2.2.isUnit
  have hmul : P * M = S := Matrix.nonsing_inv_mul_cancel_right M S hunit
  have hrows (j : Fin 2) : P 1 j = P 0 j := by
    simp [P, Matrix.mul_apply, S]
  by_contra! hnorm
  rw [entryNorm, max_le_iff, max_le_iff, max_le_iff] at hnorm
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ := hnorm
  change |(1 : Mat) 0 0 - P 0 0| ≤ 1 / 2 at h00
  change |(1 : Mat) 0 1 - P 0 1| ≤ 1 / 2 at h01
  change |(1 : Mat) 1 0 - P 1 0| ≤ 1 / 2 at h10
  change |(1 : Mat) 1 1 - P 1 1| ≤ 1 / 2 at h11
  norm_num [Matrix.one_apply, hrows] at h00 h01 h10 h11
  have hp0 : P 0 0 = 1 / 2 := by
    linarith [(abs_le.mp h00).2, (abs_le.mp h10).2]
  have hp1 : P 0 1 = 1 / 2 := by
    linarith [(abs_le.mp h01).2, (abs_le.mp h11).2]
  have heq : (P * M) 0 0 = S 0 0 := congrArg (fun A : Mat => A 0 0) hmul
  simp [M, Matrix.mul_apply, Fin.sum_univ_two, S, perturbation, hp0, hp1] at heq
  exact h.1 (by linarith)

private theorem feasible_equal (t : ℝ) (ht : 0 < t) : feasible t t := by
  have hS : S.PosSemidef := by
    have hvec : S = vecMulVec (fun _ : Fin 2 => (1 : ℝ)) (star (fun _ => 1)) := by
      ext i j
      simp [S, vecMulVec_apply]
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨ht.ne', ht.ne', Matrix.PosDef.posSemidef_add hS ?_⟩
  rw [perturbation, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simpa using ht

private theorem approximate (ε : ℝ) (hε : 0 < ε) :
    ∃ a b, feasible a b ∧ entryNorm (residual a b) < 1 / 2 + ε := by
  have hfeas := feasible_equal ε hε
  refine ⟨ε, ε, hfeas, ?_⟩
  let M := S + perturbation ε ε
  let c : ℝ := 1 / (2 + ε)
  let C : Mat := fun _ _ => c
  have hd : 0 < 2 + ε := by positivity
  have hC : C * M = S := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;>
      simp [C, c, M, S, perturbation] <;>
      field_simp <;> ring
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hfeas.2.2.isUnit
  have hprod : S * M⁻¹ = C := by
    rw [← hC, Matrix.mul_nonsing_inv_cancel_right M C hunit]
  have hc : 0 < c := one_div_pos.mpr hd
  have hhalf : c < 1 / 2 := by
    dsimp [c]
    apply (div_lt_iff₀ hd).2
    linarith
  have hdiag : 1 - c < 1 / 2 + ε := by
    suffices 1 / 2 - ε < c by linarith
    apply (lt_div_iff₀ hd).2
    nlinarith [sq_nonneg ε]
  change entryNorm (1 - S * M⁻¹) < 1 / 2 + ε
  rw [hprod]
  simp only [entryNorm, Matrix.sub_apply]
  norm_num [Matrix.one_apply, C, abs_of_pos hc, abs_of_pos (show 0 < 1 - c by
    linarith), max_lt_iff]
  exact ⟨⟨hdiag, by linarith⟩, ⟨by linarith, hdiag⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_221751.main :=
  ⟨strict_lower_bound, approximate⟩
