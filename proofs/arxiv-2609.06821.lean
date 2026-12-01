import OMAStatements.S_arxiv_2609_06821

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821.main := by
  intro V _ T _ hT leaves internal
  classical
  have hEdges : (T.edgeFinset.card : ℤ) + 1 = (Fintype.card V : ℤ) := by
    exact_mod_cast hT.card_edgeFinset
  have hDegrees : ∑ v : V, (T.degree v : ℤ) = 2 * (T.edgeFinset.card : ℤ) := by
    exact_mod_cast T.sum_degrees_eq_twice_card_edges
  have hExcess : ∑ v : V, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, hDegrees]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    omega
  have hLeaves : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) = -(leaves.card : ℤ) := by
    calc
      _ = ∑ _v ∈ leaves, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hd : T.degree v = 1 := (Finset.mem_filter.mp hv).2
        norm_num [hd]
      _ = _ := by simp
  have hSplit :
      (∑ v ∈ leaves, ((T.degree v : ℤ) - 2)) +
        (∑ v ∈ internal, ((T.degree v : ℤ) - 2)) = -2 :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => T.degree v = 1)
      (fun v => (T.degree v : ℤ) - 2)).trans hExcess
  rw [hLeaves] at hSplit
  have hCount : (leaves.card : ℤ) = 2 + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) := by
    omega
  refine ⟨hCount, fun hCubic => ?_⟩
  have hInternal : ∑ v ∈ internal, ((T.degree v : ℤ) - 2) = (internal.card : ℤ) := by
    calc
      _ = ∑ _v ∈ internal, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro v hv
        norm_num [hCubic v hv]
      _ = _ := by simp
  rw [hInternal] at hCount
  omega
