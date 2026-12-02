import OMAStatements.S_mo_360029

namespace OMA

open FiniteField

end OMA

open OMA

open FiniteField

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ ψ
  change jacobiSum χ χ = _
  by_cases h2 : χ * χ = 1
  · rw [if_pos h2]
    have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h2
    have hsq : IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff, hcard]
      have hmod : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hmod with h | h | h | h <;> simp [Nat.pow_mod, h]
    obtain ⟨u, hu⟩ := hsq
    have hneg1 : χ (-1) = 1 := by
      rw [hu, map_mul]
      change (χ * χ) u = 1
      rw [h2]
      exact MulChar.one_apply (Ne.isUnit (by intro h0; rw [h0, mul_zero] at hu; exact one_ne_zero (neg_eq_zero.mp hu)))
    conv_lhs => rhs; rw [← hinv]
    rw [jacobiSum_nontrivial_inv hχ, hneg1]
  · rw [if_neg h2]
    have hcard0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard0 h2
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F), sq]
