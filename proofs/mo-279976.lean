import OMAStatements.S_mo_279976

theorem OMA.solution : type_of% @OMA.S_mo_279976.main := by
  constructor
  · intro α β _ _ e
    exact e.diam_univ
  · intro a b c d hab hcd
    refine ⟨?_, Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le, ?_⟩
    · intro x hx y hy
      let m := min (min (x - a) (b - x)) (min (y - c) (d - y))
      have hm : 0 < m :=
        lt_min (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
          (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
      let r := m / 2
      have hr : r ≤ min (min (x - a) (b - x)) (min (y - c) (d - y)) :=
        half_le_self_iff.mpr hm.le
      simp only [le_min_iff] at hr
      obtain ⟨⟨hxa, hbx⟩, ⟨hyc, hdy⟩⟩ := hr
      let translation := IsometryEquiv.addRight (y - x)
      refine ⟨r, half_pos hm, ?_, ?_, translation.isometry, ?_⟩
      · rw [Real.ball_eq_Ioo]
        exact Set.Ioo_subset_Ioo (by linarith only [hxa]) (by linarith only [hbx])
      · rw [Real.ball_eq_Ioo]
        exact Set.Ioo_subset_Ioo (by linarith only [hyc]) (by linarith only [hdy])
      · change translation '' Metric.ball x r = Metric.ball y r
        have hxy : translation x = y := by
          change x + (y - x) = y
          ring
        rw [translation.image_ball, hxy]
    · intro h
      simpa only [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le] using h
