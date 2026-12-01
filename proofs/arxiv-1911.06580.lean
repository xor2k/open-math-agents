import OMAStatements.S_arxiv_1911_06580

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06580.main := by
  intro V W _ _ _ _ pairV pairW _ _ φ scale _ hφ
  apply LinearMap.ext
  intro x
  apply pairV.injective
  change pairV (pairV.symm (φ.dualMap (pairW (φ x)))) = pairV (scale • x)
  rw [pairV.apply_symm_apply, map_smul]
  apply LinearMap.ext
  intro y
  change pairW (φ x) (φ y) = scale * pairV x y
  exact hφ x y
