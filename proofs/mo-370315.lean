import OMAStatements.S_mo_370315

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ outer total inner
  refine ⟨fun f => ∑' i, f i, fun _ g => ∑' j, g j, fun h => ∑' p, h p,
    fun f => (outer f).hasSum, fun i g => (inner i g).hasSum, fun h => (total h).hasSum, ?_⟩
  intro h
  exact ((total h).hasSum.sigma fun i => (inner i fun j => h ⟨i, j⟩).hasSum).tsum_eq.symm
