import OMAStatements.S_mo_72250

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  calc
    _ ≤ ({r, s} : Finset (Fin m)).card := by
      apply Matrix.rank_le_card_of_support_subset
      rw [Function.support_subset_iff']
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      funext j
      change (if i = r then v j else 0) + (if i = s then w j else 0) = 0
      simp [hi.1, hi.2]
    _ ≤ 2 := (Finset.card_insert_le r {s}).trans (by simp)
