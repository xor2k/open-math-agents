import OMAStatements.S_mo_94884

open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let bump : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb : ContDiff ℝ 1 (bump : ℂ → ℝ) := bump.contDiff
  refine ⟨fun y => f y + bump y • (z - f x), hf.add (hb.smul_const _), ?_, ?_⟩
  · intro y hy
    have hdist : r ≤ dist y x := le_of_not_gt (fun h => hball h hy)
    simp [bump.zero_of_le_dist hdist]
  · have hone : bump x = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    change f x + bump x • (z - f x) = z
    rw [hone, one_smul, add_comm, sub_add_cancel]
