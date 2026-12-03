import OMAStatements.S_mo_207466

/-- The positive half-line is homeomorphic to the unit ball and has infinite diameter. -/
theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.Ioi (0 : ℝ), id, contDiff_id, rfl, ?_, ?_, ?_⟩
  · intro x _
    simp
  · exact ⟨Real.expOrderIso.toHomeomorph.symm.trans Homeomorph.unitBall⟩
  · rintro ⟨f, K, hK, _, h⟩
    let x : Set.Ioi (0 : ℝ) := ⟨2 * K + 2, Set.mem_Ioi.mpr (by positivity)⟩
    let y : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    -- adapted from `OMA.solution` in proofs/mo-475982.lean
    have himage : dist (f x) (f y) ≤ 2 := by
      rw [Subtype.dist_eq]
      calc
        _ ≤ Metric.diam (Metric.ball (0 : ℝ) 1) :=
          Metric.dist_le_diam_of_mem Metric.isBounded_ball (f x).property (f y).property
        _ ≤ 2 := by simpa using Metric.diam_ball (x := (0 : ℝ)) (r := 1) zero_le_one
    have hbound := (h x y).1.trans (mul_le_mul_of_nonneg_left himage hK.le)
    change |2 * K + 2 - 1| ≤ K * 2 at hbound
    linarith [le_abs_self (2 * K + 2 - 1)]
