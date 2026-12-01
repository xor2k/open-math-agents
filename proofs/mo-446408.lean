import OMAStatements.S_mo_446408

theorem OMA.solution : type_of% @OMA.S_mo_446408.main := by
  intro n V _ _ e d h A B
  have entry (i j : Fin n) :
      A i j • (e i * d j) - (A i j / 2) • (e i * d j - d j * e i) =
        (A i j / 2) • (if i = j then (1 : Module.End ℂ V) else 0) := by
    rw [← h i j, smul_sub, smul_add]
    module
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, entry, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_div, Finset.sum_smul]
