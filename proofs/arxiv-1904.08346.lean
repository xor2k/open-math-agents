import OMAStatements.S_arxiv_1904_08346

open OMA.S_arxiv_1904_08346
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  let S : Submodule ℂ (DotLine n) :=
    Submodule.span ℂ (Set.range (squarefree (n := n)))
  have hsquarefree (s : Finset (Fin n)) : squarefree s ∈ S :=
    Submodule.subset_span ⟨s, rfl⟩
  have hrelation (i : Fin n) :
      generator i ^ 2 + 2 * generator i *
        ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 := by
    have h : Ideal.Quotient.mk (relations n)
        (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
          ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      unfold relations
      exact Ideal.subset_span ⟨i, rfl⟩
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_sum, generator] using h
  have hmul_squarefree (i : Fin n) (s : Finset (Fin n)) :
      generator i * squarefree s ∈ S := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i ∈ s
      · let a : DotLine n := ∑ j ∈ Finset.univ.filter (· < i), generator j
        have hsplit : generator i * squarefree (s.erase i) = squarefree s := by
          simpa only [squarefree] using
            (Finset.mul_prod_erase s (generator (n := n)) hi)
        have hsum : a * squarefree s ∈ S := by
          change (∑ j ∈ Finset.univ.filter (· < i), generator j) * squarefree s ∈ S
          rw [Finset.sum_mul]
          apply S.sum_mem
          intro j hj
          exact ih j (Finset.mem_filter.mp hj).2
        have h : generator i ^ 2 + 2 * generator i * a = 0 := hrelation i
        have hreduce : generator i * squarefree s =
            -(a * squarefree s + a * squarefree s) := by
          rw [← hsplit]
          linear_combination squarefree (s.erase i) * h
        rw [hreduce]
        exact S.neg_mem (S.add_mem hsum hsum)
      · have hinsert : squarefree (insert i s) = generator i * squarefree s := by
          simp only [squarefree, Finset.prod_insert hi]
        rw [← hinsert]
        exact hsquarefree (insert i s)
  have hmul (i : Fin n) {x : DotLine n} (hx : x ∈ S) :
      generator i * x ∈ S := by
    let f := LinearMap.mulLeft ℂ (generator i)
    have hle : S ≤ Submodule.comap f S := by
      change Submodule.span ℂ (Set.range (squarefree (n := n))) ≤ Submodule.comap f S
      apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      change squarefree s ∈ Submodule.comap f S
      simpa only [Submodule.mem_comap, f, LinearMap.mulLeft_apply] using
        (hmul_squarefree i s)
    simpa only [Submodule.mem_comap, f, LinearMap.mulLeft_apply] using (hle hx)
  have hone : (1 : DotLine n) ∈ S := by
    simpa only [squarefree, Finset.prod_empty] using (hsquarefree ∅)
  have hspan : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    change S = ⊤
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := relations n) x
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap,
        Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem c hone
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      change Ideal.Quotient.mk (relations n) p * generator i ∈ S
      rw [mul_comm]
      exact hmul i hp
  refine ⟨hspan, ?_⟩
  simpa only [Fintype.card_finset, Fintype.card_fin] using
    (finrank_le_of_span_eq_top hspan)
