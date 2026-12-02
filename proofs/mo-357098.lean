import OMAStatements.S_mo_357098

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_357098.main := by
  intro F _ _ χ ψ hχ hψ
  classical
  have shift (t : F) : gaussSum χ (ψ.mulShift t) = χ⁻¹ t * gaussSum χ ψ := by
    by_cases ht : t = 0
    · subst t
      rw [AddChar.mulShift_zero, gaussSum_one_right hχ, MulChar.map_zero, zero_mul]
    · exact gaussSum_mulShift_eq χ ψ (Units.mk0 t ht)
  -- Evaluate the additive Fourier inversion sum at 1.
  calc
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = ∑ t : F, gaussSum χ (ψ.mulShift t) * ψ⁻¹ t := by
      change gaussSum χ ψ * (∑ t : F, χ⁻¹ t * ψ⁻¹ t) = _
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [shift, mul_comm (χ⁻¹ t) (gaussSum χ ψ), mul_assoc]
    _ = ∑ x : F, χ x * (∑ t : F, ψ (t * (x - 1))) := by
      simp only [gaussSum, AddChar.mulShift_apply, AddChar.inv_apply, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_sub, mul_one, sub_eq_add_neg, ψ.map_add_eq_mul, mul_assoc]
    _ = (Fintype.card F : ℂ) := by
      simp [AddChar.sum_mulShift _ hψ, sub_eq_zero, mul_ite]
