import OMAStatements.S_mo_306703
open OMA.S_mo_306703
open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![A, B, C], affineIndependent_iff_not_collinear_set.mpr h⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    first
    | exact s.independent.affineSpan_eq_top_of_card_eq_finrank_add_one (by simp [finrank_euclideanSpace])
    | exact s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace])
    | have hd : (affineSpan ℝ (Set.range s.points)).direction = ⊤ := by
        rw [direction_affineSpan]
        apply Submodule.eq_top_of_finrank_eq
        rw [s.independent.finrank_vectorSpan (n := 2) (by simp)]
        simp [finrank_euclideanSpace]
      have hp : s.points 0 ∈ affineSpan ℝ (Set.range s.points) :=
        subset_affineSpan ℝ _ ⟨0, rfl⟩
      apply top_unique
      intro x _
      have hv : x -ᵥ s.points 0 ∈ (affineSpan ℝ (Set.range s.points)).direction := by
        rw [hd]
        exact Submodule.mem_top
      have hx := AffineSubspace.vadd_mem_of_mem_direction hv hp
      rwa [vsub_vadd] at hx
  refine ⟨s.circumsphere, ⟨s.mem_circumsphere 0, s.mem_circumsphere 1, s.mem_circumsphere 2⟩, ?_⟩
  intro S hS
  obtain ⟨hA, hB, hC⟩ := hS
  have hs : ∀ i, dist (s.points i) S.center = S.radius := by
    intro i
    fin_cases i <;> first | exact hA | exact hB | exact hC
  have hc : S.center = s.circumsphere.center :=
    s.eq_circumcenter_of_dist_eq (by simp [hspan]) hs
  apply Sphere.ext
  · exact hc
  · have hh : dist (s.points 0) s.circumsphere.center = s.circumsphere.radius :=
      s.mem_circumsphere 0
    rw [← hc] at hh
    exact (hs 0).symm.trans hh
