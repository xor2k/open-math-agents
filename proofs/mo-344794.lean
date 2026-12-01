import OMAStatements.S_mo_344794

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ ultrametric L f hf r hr
  let : IsUltrametricDist X := ⟨ultrametric⟩
  let choose (s : {s : Set X // s.Nonempty}) : X := s.property.some
  let rep (x : X) : X := choose ⟨Metric.ball x r, ⟨x, Metric.mem_ball_self hr⟩⟩
  have hrep (x : X) : dist (rep x) x < r := by
    change rep x ∈ Metric.ball x r
    exact Set.Nonempty.some_mem _
  have hsame (x y : X) (h : dist x y < r) : rep x = rep y := by
    have hball : Metric.ball x r = Metric.ball y r :=
      IsUltrametricDist.ball_eq_of_mem (by simpa only [Metric.mem_ball, dist_comm y x] using h)
    exact congrArg choose (Subtype.ext hball)
  have hdist (x y : X) : dist (rep x) (rep y) ≤ dist x y := by
    by_cases h : dist x y < r
    · rw [hsame x y h, dist_self]
      exact dist_nonneg
    · have hfar : r ≤ dist x y := le_of_not_gt h
      calc
        dist (rep x) (rep y) ≤ max (dist (rep x) x) (dist x (rep y)) :=
          ultrametric _ _ _
        _ ≤ dist x y := by
          refine max_le ((hrep x).le.trans hfar) ((ultrametric x y (rep y)).trans ?_)
          rw [dist_comm y (rep y)]
          exact max_le le_rfl ((hrep y).le.trans hfar)
  refine ⟨fun x => f (rep x), LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro x y
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hdist x y) L.property)
  · intro x y h
    exact congrArg f (hsame x y h)
  · intro x
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hrep x).le L.property)
