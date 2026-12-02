import OMAStatements.S_mo_98197
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Ring

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hS hdet
  have hHermitian : S.IsHermitian := isHermitian_iff_isSymm.mpr hS
  let e := hHermitian.eigenvalues
  have hdiag : S = Unitary.conjStarAlgAut ℝ _ hHermitian.eigenvectorUnitary (diagonal e) :=
    hHermitian.spectral_theorem
  -- The trace of a power is the sum of the corresponding powers of the eigenvalues.
  -- adapted from `cert_nonzero` in proofs/mo-284895.lean
  have htrace (k : ℕ) : (S ^ k).trace = ∑ i, e i ^ k := by
    rw [hdiag, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    rfl
  have hform : OMA.S_mo_98197.q0 S = 2 * (S ^ 2).trace - S.trace ^ 2 := by
    simp only [OMA.S_mo_98197.q0, pow_two S, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.mul_apply, hS.apply 1 0, hS.apply 2 0, hS.apply 2 1]
    ring
  have hzero : e 0 * e 1 * e 2 = 0 := by
    have hd : S.det = ∏ i, e i := hHermitian.det_eq_prod_eigenvalues
    rw [hdet, Fin.prod_univ_three] at hd
    exact hd.symm
  have htrace₁ : S.trace = ∑ i, e i := by simpa only [pow_one] using htrace 1
  rw [hform, htrace 2, htrace₁]
  simp only [Fin.sum_univ_three]
  rcases mul_eq_zero.mp hzero with h01 | h2
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · rw [h0]
      calc
        0 ≤ (e 1 - e 2) ^ 2 := sq_nonneg _
        _ = _ := by ring
    · rw [h1]
      calc
        0 ≤ (e 0 - e 2) ^ 2 := sq_nonneg _
        _ = _ := by ring
  · rw [h2]
    calc
      0 ≤ (e 0 - e 1) ^ 2 := sq_nonneg _
      _ = _ := by ring
