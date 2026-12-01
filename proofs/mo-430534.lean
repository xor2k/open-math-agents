import OMAStatements.S_mo_430534

open Matrix OMA.S_mo_430534

/-- Negating both orthogonal factors preserves the identity pair and changes the entry sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdet : I.det ≠ 0 := by simp [I]
  refine ⟨I, I, hdet, hdet, ?_⟩
  intro f
  have htri (i j : Fin 2) (h : j < i) : I i j = 0 ∧ I i j = 0 := by
    have hzero : I i j = 0 := Matrix.one_apply_ne (ne_of_gt h)
    exact ⟨hzero, hzero⟩
  have hpos : IsQZ I I I I I I :=
    ⟨by simp [I], by simp [I], htri, by simp [I], by simp [I]⟩
  -- adapted from `even_O3` in oeis-a071307.lean
  have hnegOrth : (-I)ᵀ * (-I) = 1 := by
    rw [Matrix.transpose_neg, neg_mul_neg]
    exact hpos.1
  have hnegProd : I = (-I) * I * (-I)ᵀ := by
    simp [I, Matrix.transpose_neg]
  have hneg : IsQZ I I (-I) I I (-I) :=
    ⟨hnegOrth, hnegOrth, htri, hnegProd, hnegProd⟩
  have hposObj : objective I I I I = 8 := by
    norm_num [objective, Fin.sum_univ_two, I, Matrix.one_apply]
  have hnegObj : objective (-I) I I (-I) = 0 := by
    norm_num [objective, Fin.sum_univ_two, I, Matrix.one_apply, Matrix.neg_apply]
  by_cases h : f I I = 8
  · exact ⟨-I, I, I, -I, hneg, by rw [hnegObj, h]; norm_num⟩
  · exact ⟨I, I, I, I, hpos, by rw [hposObj]; exact Ne.symm h⟩
