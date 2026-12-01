import OMAStatements.S_arxiv_1808_07923

open Filter Set Metric OMA.S_arxiv_1808_07923

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_07923.main := by
  intro G X Y _ _ _ _ _ _ _ Z e _ _ _ _ _
  constructor
  · intro h C hC ε hε
    have hr : 0 < ε / 3 := div_pos hε (by norm_num)
    let U : Set (Set Y) := range (fun y : Y => ball y (ε / 3))
    have hOpen : ∀ V ∈ U, IsOpen V := by
      rintro V ⟨y, rfl⟩
      exact isOpen_ball
    have hCover : ⋃₀ U = univ := by
      apply eq_univ_of_forall
      intro y
      exact mem_sUnion.mpr ⟨ball y (ε / 3), mem_range_self y, mem_ball_self hr⟩
    filter_upwards [h C hC U hOpen hCover] with g hg
    obtain ⟨V, ⟨y, rfl⟩, hsub⟩ := hg
    calc
      diam (translated e C g) ≤ diam (ball y (ε / 3)) := diam_mono hsub isBounded_ball
      _ ≤ 2 * (ε / 3) := diam_ball hr.le
      _ < ε := by linarith
  · intro h C hC U hOpen hCover
    obtain ⟨δ, hδ, hBall⟩ := lebesgue_number_lemma_of_metric_sUnion
      (isCompact_univ : IsCompact (univ : Set Y)) hOpen (le_of_eq hCover.symm)
    filter_upwards [h C hC δ hδ] with g hg
    rcases eq_empty_or_nonempty (translated e C g) with hEmpty | ⟨y, hy⟩
    · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
      obtain ⟨V, hV, _⟩ := hBall y (mem_univ y)
      exact ⟨V, hV, hEmpty ▸ empty_subset V⟩
    · obtain ⟨V, hV, hsub⟩ := hBall y (mem_univ y)
      refine ⟨V, hV, fun z hz => hsub (mem_ball.mpr ?_)⟩
      exact (dist_le_diam_of_mem isBounded_of_compactSpace hz hy).trans_lt hg
