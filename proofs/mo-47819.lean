import OMAStatements.S_mo_47819

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_47819.main := by
  classical
  intro K L _ _ _ _ _ _ _ _ _ ζ Lfn h σ
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hc : Fintype.card (Additive (L ≃ₐ[K] L)) = Module.finrank K L := by
    exact (Fintype.card_congr Additive.toMul).trans
      (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L))
  have hn : (Module.finrank K L : ℂ) ≠ 0 := by
    rw [← hc]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  simp only [h, Finset.mul_sum, ← mul_assoc, ← starRingEnd_apply,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have ho (a : Additive (L ≃ₐ[K] L)) :
      (∑ χ : AddChar (Additive (L ≃ₐ[K] L)) ℂ, χ a) =
        if a = 0 then (Fintype.card (Additive (L ≃ₐ[K] L)) : ℂ) else 0 := by
    convert AddChar.sum_apply_eq_ite a using 1
    congr 2
    exact Subsingleton.elim _ _
  simp [ho, hc, neg_add_eq_zero, ite_mul]
