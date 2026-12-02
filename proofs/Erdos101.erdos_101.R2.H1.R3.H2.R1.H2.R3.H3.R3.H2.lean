import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R3
import Mathlib

/-! Differentiating a bivariate polynomial in one variable does not raise the total degree:
each monomial `c x^s` goes to `c s_i x^(s - e_i)`, whose degree is at most that of `s`. -/

lemma pderiv_totalDegree_le {σ : Type*} [DecidableEq σ] (i : σ) (F : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 : (s - Finsupp.single i 1).sum (fun _ e => e) ≤ s.sum (fun _ e => e) := by
    have hsub : (s - Finsupp.single i 1).support ⊆ s.support := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      simp [h0]
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl)]
    unfold Finsupp.sum
    apply Finset.sum_le_sum
    intro x _
    simp
  exact h1.trans (MvPolynomial.le_totalDegree hs)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R3_H3_R3.H2
  intro F
  exact pderiv_totalDegree_le _ F
