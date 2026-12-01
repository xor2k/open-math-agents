import OMAStatements.S_mo_370501

open PowerSeries
open scoped PowerSeries BigOperators

/-- Reversion of a series with linear coefficient one gives the coefficient recurrence, and
the quadratic coefficient is the negative of the original quadratic coefficient. -/
theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  let A : ℝ⟦X⟧ := 1 + X ^ 2 * S_mo_370501.tail γ
  let P := S_mo_370501.reciprocalExpansion γ
  have hA0 : A.constantCoeff = 1 := by simp [A]
  have hA1 : A.coeff 1 = 0 := by simp [A, coeff_X_pow_mul']
  have hP0 : P.constantCoeff = 0 := by simp [P, S_mo_370501.reciprocalExpansion]
  -- adapted from `F_one` in proofs/oeis-a183161.lean
  have hP1 : P.coeff 1 = 1 := by
    change coeff (0 + 1) (X * A⁻¹) = 1
    rw [coeff_succ_X_mul]
    simp [hA0]
  have hP2 : P.coeff 2 = 0 := by
    change coeff (1 + 1) (X * A⁻¹) = 0
    rw [coeff_succ_X_mul, coeff_inv]
    simp [Finset.Nat.antidiagonal_succ, hA1]
  let : Invertible (P.coeff 1) := invertibleOfNonzero (by simp [hP1])
  let Q := P.substInv
  have hQ0 : Q.coeff 0 = 0 := by simp [Q]
  -- adapted from `coeff_one_uz` in proofs/oeis-a365574.lean
  have hQ1 : Q.coeff 1 = 1 := by
    change (P.substInv).coeff 1 = 1
    rw [coeff_one_substInv]
    exact invOf_eq_right_inv (by rw [hP1, mul_one])
  have hrec (n : ℕ) :
      Q.coeff (n + 2) =
        -coeff (n + 2) (P.subst (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by
    simp only [Q, substInv, coeff_mk]
    rw [substInvFun.eq_3]
    · simp [invOf_eq_inv, hP1]
    · omega
  have htrunc : (∑ i : Fin 2, C (Q.coeff i.val) * X ^ i.val) = X := by
    simp [Fin.sum_univ_two, hQ0, hQ1]
  have hQ2 : Q.coeff 2 = 0 := by
    simpa [htrunc, hP2] using hrec 0
  exact ⟨Q, subst_substInv_right P hP0, subst_substInv_left P hP0, hQ0, hQ1, hQ2, hrec⟩
