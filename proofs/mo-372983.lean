import OMAStatements.S_mo_372983

open OMA.S_mo_372983

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  let w : List Letter := [(0, false), (1, false), (0, true)]
  have hc : crystalWord w = none := by decide
  have hn : lieWord w 0 1 ≠ 0 := by
    simp only [w, lieWord, List.foldl_cons, List.foldl_nil, lieStep,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [unitMat, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  exact hn (congrArg (fun m : Mat => m 0 1) (h w hc))
