import OMAStatements.S_arxiv_2005_05637

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05637.main := by
  intro R A V _ _ _ edge c connected
  let S := Algebra.adjoin R {x : A | ∃ u v, edge u v ∧ x = c v - c u}
  have difference_mem {u v : V} (h : Relation.EqvGen edge u v) : c v - c u ∈ S := by
    induction h with
    | rel u v huv => exact Algebra.subset_adjoin ⟨u, v, huv, rfl⟩
    | refl u =>
      rw [sub_self]
      exact S.zero_mem
    | symm u v _ ih =>
      simpa only [neg_sub] using S.neg_mem ih
    | trans u v w _ _ huv hvw =>
      simpa only [sub_add_sub_cancel] using S.add_mem hvw huv
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨u, v, _, rfl⟩
    exact difference_mem (connected u v)
  · apply Algebra.adjoin_le
    rintro _ ⟨u, v, _, rfl⟩
    by_cases huv : u = v
    · subst v
      rw [sub_self]
      exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin ⟨u, v, huv, rfl⟩
