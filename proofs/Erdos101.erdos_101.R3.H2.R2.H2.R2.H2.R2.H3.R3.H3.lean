import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R3
import Mathlib

/-! Differentiation does not raise total degree: write `F` as a sum of monomials; the derivative
of `monomial s c` is a monomial with exponent `s - single 0 1`, whose degree is at most that of `s`. -/

namespace PDegAux

lemma sum_tsub_le (s : Fin 2 →₀ ℕ) :
    ((s - Finsupp.single 0 1).sum fun _ e => e) ≤ s.sum fun _ e => e := by
  have h : ∀ t : Fin 2 →₀ ℕ, (t.sum fun _ e => e) = t 0 + t 1 := by
    intro t
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two]
  rw [h, h]
  have : (s - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 ≤ s 0 := by simp
  have h1 : (s - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 ≤ s 1 := by simp
  omega

end PDegAux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R3.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R3.H3
  intro F
  conv_lhs => rw [F.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  exact (PDegAux.sum_tsub_le s).trans (by
    have := MvPolynomial.le_totalDegree hs
    simpa using this)
