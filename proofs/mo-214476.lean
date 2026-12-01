import OMAStatements.S_mo_214476

open scoped BigOperators

-- The curvature trace extends the one-modulus calculation of Kanazawa and Zhou
-- (Lectures on BCOV Holomorphic Anomaly Equations, §4.2).
theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hK hH hE hL hR
  have hIndicator (k : Fin n) :
      (if i = k then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
        (if k = j then (if i = j then 1 else 0) else 0) := by
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  have hTrace : D L = ((n : ℂ) + 1) * (if i = j then 1 else 0) -
      ∑ k, ∑ m, C k m * B k m := by
    rw [hL]
    simp only [hR, ↓reduceIte, mul_one, hIndicator, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul]
  simp only [hE, map_smul, map_add, map_sub, hK, hTrace, hH, smul_eq_mul, add_zero]
  ring
