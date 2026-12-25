import OMAStatements.S_mo_34288

theorem OMA.solution : type_of% @OMA.S_mo_34288.main := by
  intro K L _ _ _ u t ht spanU σ
  have sq : (σ u) ^ 2 = u ^ 2 := by
    rw [← map_pow, ht, σ.commutes]
  have fixed : σ u = u → σ = 1 := by
    intro h
    apply AlgEquiv.ext
    intro x
    obtain ⟨a,b,rfl⟩ := spanU x
    rw [map_add, map_mul, σ.commutes, σ.commutes, h]
    rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · exact Or.inl (fixed h)
  by_cases hc : (2 : L) = 0
  · left
    apply fixed
    rw [h, neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, hc, zero_mul])]
  · exact Or.inr ⟨h,hc⟩
