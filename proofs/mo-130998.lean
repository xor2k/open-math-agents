import OMAStatements.S_mo_130998
import Mathlib

open Filter Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F _ hinterp z hz
  let r : ℝ := 1 - dist z 0
  have hr : 0 < r := sub_pos.mpr (mem_ball.mp hz)
  have hsub : ball z r ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball' (by simp [r])
  let C : ℝ := 2 * (2 / r) / r
  have hC : 0 < C := by
    dsimp [C]
    positivity
  -- The removable divided difference of any interpolant satisfies a uniform
  -- Schwarz bound, so its values at the two sample points are close.
  have hcompare (u v : ℂ) (hu : u ∈ ball z r) (hv : v ∈ ball z r)
      (huz : u ≠ z) (hvz : v ≠ z) :
      dist (slope F z u) (slope F z v) ≤ C * dist u z + C * dist v z := by
    obtain ⟨g, hg, hmaps, hgz, hgu, hgv⟩ := hinterp z hz u (hsub hu) v (hsub hv)
    have hg' := hg.mono hsub
    have hgmap : MapsTo g (ball z r) (closedBall (g z) 2) := by
      intro w hw
      have hw' := mem_ball.mp (hmaps (hsub hw))
      have hz' := mem_ball.mp (hmaps hz)
      exact mem_closedBall.mpr <| (dist_triangle_right (g w) (g z) 0).trans (by linarith)
    have hd := (Complex.differentiableOn_dslope (ball_mem_nhds z hr)).mpr hg'
    have hdmap : MapsTo (dslope g z) (ball z r) (closedBall (dslope g z z) (2 * (2 / r))) := by
      intro w hw
      apply mem_closedBall.mpr
      have hw' := Complex.norm_dslope_le_div_of_mapsTo_ball hg' hgmap hw
      have hz' := Complex.norm_dslope_le_div_of_mapsTo_ball hg' hgmap (mem_ball_self hr)
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by simpa only [two_mul] using add_le_add hw' hz')
    have hbound (w : ℂ) (hw : w ∈ ball z r) :
        dist (dslope g z w) (dslope g z z) ≤ C * dist w z :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hdmap hw
    have hu' : dslope g z u = slope F z u := by
      rw [dslope_of_ne _ huz, slope_def_field, slope_def_field, hgz, hgu]
    have hv' : dslope g z v = slope F z v := by
      rw [dslope_of_ne _ hvz, slope_def_field, slope_def_field, hgz, hgv]
    rw [← hu', ← hv']
    exact (dist_triangle_right _ _ _).trans (add_le_add (hbound u hu) (hbound v hv))
  have hc : Cauchy (map (slope F z) (𝓝[≠] z)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let δ := min r (ε / 2 / C)
    have hδ : 0 < δ := lt_min hr (by positivity)
    refine ⟨slope F z '' (ball z δ ∩ {z}ᶜ), ?_, ?_⟩
    · apply mem_map.mpr
      exact mem_of_superset (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩)
        (fun w hw => mem_image_of_mem _ hw)
    · rintro _ ⟨u, ⟨hu, huz⟩, rfl⟩ _ ⟨v, ⟨hv, hvz⟩, rfl⟩
      have hu' : u ∈ ball z r := ball_subset_ball (min_le_left _ _) hu
      have hv' : v ∈ ball z r := ball_subset_ball (min_le_left _ _) hv
      have hsmall (w : ℂ) (hw : w ∈ ball z δ) : C * dist w z < ε / 2 := by
        rw [mul_comm, ← lt_div_iff₀ hC]
        exact (mem_ball.mp hw).trans_le (min_le_right _ _)
      apply (hcompare u v hu' hv' huz hvz).trans_lt
      simpa only [add_halves] using add_lt_add (hsmall u hu) (hsmall v hv)
  obtain ⟨d, hd⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr hd).differentiableAt.differentiableWithinAt
