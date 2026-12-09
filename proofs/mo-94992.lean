import OMAStatements.S_mo_94992

theorem OMA.solution : type_of% @OMA.S_mo_94992.main := by
  intro xs
  induction xs with
  | nil =>
    intro t
    rw [OMA.S_mo_94992.subsetSumTable, Finsupp.single_apply]
    by_cases h : (0:ℤ) = t
    · subst h; simp
    · rw [if_neg h]; simp [List.sublists', h]
  | cons a xs ih =>
    intro t
    rw [OMA.S_mo_94992.subsetSumTable, Finsupp.onFinset_apply, ih, ih, List.sublists'_cons,
      List.countP_append, List.countP_map]
    congr 1
    apply List.countP_congr
    intro ys _
    simp only [Function.comp, List.sum_cons]
    by_cases h : ys.sum = t - a
    · have : a + ys.sum = t := by omega
      simp [h, this]
    · have : ¬ a + ys.sum = t := by omega
      simp [h, this]
