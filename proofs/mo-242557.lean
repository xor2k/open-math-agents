import OMAStatements.S_mo_242557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242557.main := by
  intro K _ n hn
  have key : ∀ p : Fin 3 → K, OMA.S_mo_242557.IsSingularPoint K n p ↔
      (p 0 * p 1 - p 2 ^ n = 0 ∧ p 1 = 0 ∧ p 0 = 0 ∧ (n : K) * p 2 ^ (n - 1) = 0) := by
    intro p
    simp [OMA.S_mo_242557.IsSingularPoint, OMA.S_mo_242557.F, Fin.forall_fin_succ,
      MvPolynomial.pderiv_X, Derivation.leibniz_pow, Pi.single_apply]
  constructor
  · intro h2 p
    rw [key]
    constructor
    · rintro ⟨-, h1, h0, h⟩
      have h3 : p 2 = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hn
        · exact pow_eq_zero_iff (by omega) |>.mp h
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h3
    · rintro rfl
      have a : n ≠ 0 := by omega
      have b : n - 1 ≠ 0 := by omega
      simp [a, b]
  · rintro rfl p h
    have := ((key p).mp h).2.2.2
    simp at this
