import OMAStatements.S_arxiv_2604_00124

open scoped BigOperators
open OMA.S_arxiv_2604_00124
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    simp only [shuffle, multiplyBySum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hsum : (∑ x : L ⊕ R, z x) =
        (∑ i : L, z (σ (Sum.inl i))) + ∑ j : R, z (σ (Sum.inr j)) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [hsum]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hprod
    rw [map_mul] at hprod ⊢
    have hne : translate p f ≠ 0 := by
      intro h
      exact hprod (by rw [h, zero_mul])
    have hsum : (translate p (∑ i : ι, X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
      rw [map_sum]
      apply totalDegree_finsetSum_le
      intro i _
      simp only [OMA.S_arxiv_2604_00124.translate, eval₂Hom_X']
      exact (totalDegree_add _ _).trans (by simp)
    have hdeg : (translate p f * translate p (∑ i : ι, X i)).totalDegree ≤
        (translate p f).totalDegree + 1 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add_left hsum _)
    have hbound := hf k p hk hp hne
    omega
