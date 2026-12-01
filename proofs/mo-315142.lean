import OMAStatements.S_mo_315142

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho
  have signed_sum (K : Type) [Fintype K] (roots : K → E) (π : Equiv.Perm K)
      (flips : K → Prop) [DecidablePred flips]
      (h : ∀ k, w (roots k) = if flips k then -roots (π k) else roots (π k)) :
      w (∑ k, roots k) = (∑ k, roots k) -
        (2 : ℚ) • (∑ k, if flips k then roots (π k) else 0) := by
    calc
      w (∑ k, roots k) = ∑ k, w (roots k) := map_sum w _ _
      _ = ∑ k, (roots (π k) - (2 : ℚ) • (if flips k then roots (π k) else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [h k]
        by_cases hk : flips k
        · rw [if_pos hk, if_pos hk, two_smul]
          abel
        · simp [hk]
      _ = (∑ k, roots k) - (2 : ℚ) • (∑ k, if flips k then roots (π k) else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp π roots]
  dsimp only
  rw [LinearEquiv.map_smul, map_sub, signed_sum I even σ ne he, signed_sum J odd τ no ho]
  have half_mul_two : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  simp only [smul_sub, smul_smul, half_mul_two, one_smul]
  abel
