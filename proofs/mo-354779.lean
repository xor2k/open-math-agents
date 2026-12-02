import OMAStatements.S_mo_354779

private theorem diagonal_eq_parts (aPlus aMinus x : ℝ) :
    (if 0 ≤ x then aPlus else aMinus) * x ^ 2 =
      aPlus * x⁺ ^ 2 + aMinus * x⁻ ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx]
    simp
  · have hx' := le_of_not_ge hx
    rw [if_neg hx, posPart_eq_zero.mpr hx', negPart_eq_neg.mpr hx']
    simp

/-- For a fixed difference, the positive and negative parts minimize the lifted diagonal sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c ha
  constructor
  · intro h u v hu hv
    refine (h (u - v)).trans (add_le_add_right (Finset.sum_le_sum ?_) _)
    intro i _
    rw [diagonal_eq_parts, Pi.sub_apply]
    -- The bounds on the two parts are adapted from `mem_body_of_parts` in proofs/mo-29000.lean.
    have hpos : (u i - v i)⁺ ≤ u i :=
      max_le (sub_le_self _ (hv i)) (hu i)
    have hneg : (u i - v i)⁻ ≤ v i :=
      max_le (by simpa only [neg_sub] using sub_le_self (v i) (hu i)) (hv i)
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (posPart_nonneg _) (hu i)).mpr hpos) (ha i).1.le)
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (negPart_nonneg _) (hv i)).mpr hneg) (ha i).2.le)
  · intro h x
    have hLift := h x⁺ x⁻ (fun i => posPart_nonneg (x i)) (fun i => negPart_nonneg (x i))
    simpa only [posPart_sub_negPart, Pi.posPart_apply, Pi.negPart_apply, diagonal_eq_parts]
      using hLift
