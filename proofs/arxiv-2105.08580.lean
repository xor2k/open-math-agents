import OMAStatements.S_arxiv_2105_08580

open OMA.S_arxiv_2105_08580

/-- A charged hook length is the bead position in the first component minus
the gap position in the second component. -/
private theorem ch_eq_bead_sub_gap (la mu : List ℕ) (sa sb : ℤ) (c d : ℕ) :
    ch la mu sa sb c d =
      ((part la c : ℤ) - c + sa + 1) - (d - (conj mu d : ℤ) + sb) := by
  unfold ch
  ring

private theorem hooksThree :
    H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
  simp only [H, ch_eq_bead_sub_gap, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  decide

private theorem hooksTwo :
    H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
  simp only [H, ch_eq_bead_sub_gap, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  rw [hooksThree, hooksTwo]
  refine ⟨rfl, by decide, by decide, by decide, ?_, rfl, by decide, by decide⟩
  intro e he
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  have bounded : ∀ h ∈ ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ),
      h ≠ 0 ∧ h.natAbs ≤ 3 := by decide
  intro h hh hdvd
  obtain ⟨nonzero, small⟩ := bounded h hh
  have large : 3 < e.natAbs := by omega
  exact (not_lt_of_ge (Int.natAbs_le_of_dvd_ne_zero hdvd nonzero)) (lt_of_le_of_lt small large)
