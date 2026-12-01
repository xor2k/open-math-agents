import OMAStatements.S_mo_317134

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAne hBne R hR
  constructor
  · intro hAB
    let f (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
      R * (Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B))
    have hsum (x : EuclideanSpace ℝ (Fin n)) :
        0 < Metric.infDist x A + Metric.infDist x B := by
      by_cases hx : x ∈ A
      · have hxB := Set.disjoint_left.mp hAB hx
        exact add_pos_of_nonneg_of_pos Metric.infDist_nonneg
          ((hB.isClosed.notMem_iff_infDist_pos hBne).mp hxB)
      · exact add_pos_of_pos_of_nonneg
          ((hA.isClosed.notMem_iff_infDist_pos hAne).mp hx) Metric.infDist_nonneg
    have hdistA := Metric.continuous_infDist_pt A
    have hdistB := Metric.continuous_infDist_pt B
    have hf : Continuous f :=
      continuous_const.mul (hdistA.div (hdistA.add hdistB) fun x => (hsum x).ne')
    have hheightA (x) (hx : x ∈ A) : f x = 0 := by
      simp [f, Metric.infDist_zero_of_mem hx]
    have hheightB (y) (hy : y ∈ B) : f y = R := by
      have hzero := Metric.infDist_zero_of_mem hy
      have hnonzero : Metric.infDist y A ≠ 0 := by
        simpa only [hzero, add_zero] using (hsum y).ne'
      simp [f, hzero, hnonzero]
    refine ⟨isEmbedding_graph hf, hheightA, hheightB, ?_⟩
    intro x hx y hy
    change R ≤ max (dist x y) (dist (f x) (f y))
    rw [hheightA x hx, hheightB y hy, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR]
    exact le_max_right _ _
  · rintro ⟨_, hheightA, hheightB, _⟩
    exact Set.disjoint_left.mpr fun x hx hy =>
      hR.ne' ((hheightB x hy).symm.trans (hheightA x hx))
