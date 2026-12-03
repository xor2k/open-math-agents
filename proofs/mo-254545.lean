import OMAStatements.S_mo_254545

open OMA.S_mo_254545

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  constructor
  · intro h
    have hξ : ξ = 0 := by
      by_contra hne
      have hξpos : 0 < ξ ^ 2 :=
        lt_of_le_of_ne (sq_nonneg ξ) (pow_ne_zero 2 hne).symm
      have hprod : a * ξ ^ 2 < 0 := mul_neg_of_neg_of_pos ha hξpos
      nlinarith only [h, sq_nonneg τ, hprod]
    have hτsq : τ ^ 2 = 0 := by
      simpa [hξ, pow_two] using h
    have hτ : τ = 0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hτsq
    exact ⟨hτ, hξ⟩
  · simp
