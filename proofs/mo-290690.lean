import OMAStatements.S_mo_290690
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := by
  rintro ⟨E, hE⟩
  have key : ∀ a : Fin 3 → ℂ, a 0 ≠ 0 → a ∈ OMA.S_mo_290690.goodCyclesᶜ := by
    intro a ha
    simp only [Set.mem_compl_iff, OMA.S_mo_290690.goodCycles, Set.mem_setOf_eq, not_not]
    refine ⟨![![0, a 2 / a 0, 0], ![0, (a 2 - a 1) / a 0, 1]], affineIndependent_of_ne ℂ ?_, ?_⟩
    · intro h
      have := congrFun h 2
      simp at this
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [OMA.S_mo_290690.support, OMA.S_mo_290690.divisor] <;> field_simp <;> ring
  have hgood : (![0, 0, 1] : Fin 3 → ℂ) ∈ OMA.S_mo_290690.goodCycles := by
    rintro ⟨p, -, hp⟩
    have := hp ⟨0, rfl⟩
    simp [OMA.S_mo_290690.support, OMA.S_mo_290690.divisor] at this
    rw [this.2] at this
    simp at this
  have hbad : (![0, 0, 1] : Fin 3 → ℂ) ∈ OMA.S_mo_290690.goodCyclesᶜ := by
    rw [hE]
    intro f hf
    have h1 : f * MvPolynomial.X 0 = 0 := by
      apply MvPolynomial.funext
      intro a
      simp only [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases ha : a 0 = 0
      · simp [ha]
      · have := key a ha
        rw [hE] at this
        simp [this f hf]
    have : f = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h (MvPolynomial.X_ne_zero _)
    simp [this]
  exact hbad hgood
