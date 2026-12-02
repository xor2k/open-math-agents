import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib

/-! Differentiation does not raise total degree: the partial derivative of a monomial `c x^s`
in the variable `i` is `c s_i x^(s - e_i)`, whose degree is at most that of `x^s`. -/

namespace PDerivDeg

lemma le_of_pderiv (i : Fin 2) (F : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 : (s - Finsupp.single i 1).sum (fun _ e => e) ≤ s.sum (fun _ e => e) := by
    have := Finsupp.degree_mono (tsub_le_self : s - Finsupp.single i 1 ≤ s)
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at this
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact this
  refine h1.trans ?_
  exact MvPolynomial.le_totalDegree hs

end PDerivDeg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro F
  exact PDerivDeg.le_of_pderiv 0 F
