import OMAStatements.S_mo_352571

open OMA.S_mo_352571

theorem OMA.solution : type_of% @OMA.S_mo_352571.main := by
  intro R M N _ _ _ _ _ r φ α
  induction α using Ordinal.limitRecOn with
  | zero =>
      unfold divFiltration
      rw [Ordinal.limitRecOn_zero, Ordinal.limitRecOn_zero]
      exact le_top
  | add_one α ih =>
      have h : φ.comp (mulBy R M r) = (mulBy R N r).comp φ := by
        ext x
        exact φ.map_smul r x
      unfold divFiltration
      rw [Ordinal.limitRecOn_add_one, Ordinal.limitRecOn_add_one,
          ← Submodule.map_comp, h, Submodule.map_comp]
      exact Submodule.map_mono ih
  | limit α hα ih =>
      unfold divFiltration
      rw [Ordinal.limitRecOn_limit α _ _ _ hα, Ordinal.limitRecOn_limit α _ _ _ hα]
      refine le_iInf fun b => le_trans ?_ (ih b.1 b.2)
      exact Submodule.map_mono (iInf_le _ b)
