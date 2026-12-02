import OMAStatements.S_mo_163659

open OMA.S_mo_163659

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hdet x C
  have hinv : entrySquares A⁻¹ = minorSquares A := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    unfold entrySquares minorSquares
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul,
      Nat.mul_comm (j.val + i.val) 2, pow_mul]
    norm_num
  have hentries : 0 ≤ entrySquares A := by
    unfold entrySquares
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  unfold frobeniusNorm
  rw [hinv]
  constructor
  · constructor
    · rintro ⟨hA, hInv⟩
      have hx := (Real.sqrt_nonneg _).trans_lt hA
      exact ⟨hx, max_lt_iff.mpr ⟨(Real.sqrt_lt' hx).mp hA, (Real.sqrt_lt' hx).mp hInv⟩⟩
    · rintro ⟨hx, hmax⟩
      obtain ⟨hA, hInv⟩ := max_lt_iff.mp hmax
      exact ⟨(Real.sqrt_lt' hx).mpr hA, (Real.sqrt_lt' hx).mpr hInv⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hentries]
