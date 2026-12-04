import OMAStatements.S_mo_338461
import Mathlib

open OMA.S_mo_338461

theorem OMA.solution : type_of% @OMA.S_mo_338461.main := by
  intro ι 𝕜 E _ _ _ _ _ _ α lam
  have hs : X (𝕜 := 𝕜) α lam ⊆ Metric.sphere (-rho (𝕜 := 𝕜) α) ‖lam + rho (𝕜 := 𝕜) α‖ := by
    intro y hy
    change Relation.ReflTransGen (down (𝕜 := 𝕜) α) lam y at hy
    induction hy with
    | refl => simp [sub_neg_eq_add]
    | tail _ hxy ih =>
      rcases hxy.1 with ⟨i, rfl⟩
      simp only [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add] at ih ⊢
      rw [dot, sub_add_cancel, LinearIsometryEquiv.norm_map, ih]
  refine ⟨hs, Set.Subset.antisymm ?_ ?_⟩
  · exact extremePoints_convexHull_subset
  · intro y hy
    have hc : convexHull ℝ (X (𝕜 := 𝕜) α lam) ⊆ Metric.closedBall (-rho (𝕜 := 𝕜) α) ‖lam + rho (𝕜 := 𝕜) α‖ := by
      apply convexHull_min (hs.trans Metric.sphere_subset_closedBall)
      exact convex_closedBall _ _
    have hsc : StrictConvex ℝ (Metric.closedBall (-rho (𝕜 := 𝕜) α) ‖lam + rho (𝕜 := 𝕜) α‖) := by
      exact strictConvex_closedBall ℝ _ _
    refine ⟨subset_convexHull ℝ _ hy, ?_⟩
    intro a ha b hb hab
    by_cases h : a = b
    · subst b
      rcases hab with ⟨p, q, hp, hq, hpq, heq⟩
      rwa [← add_smul, hpq, one_smul] at heq
    · let : Nontrivial E := ⟨⟨a, b, h⟩⟩
      have hr : ‖lam + rho (𝕜 := 𝕜) α‖ ≠ 0 := by
        intro hz
        have hca := hc ha
        have hcb := hc hb
        simp only [hz, Metric.closedBall_zero, Set.mem_singleton_iff] at hca hcb
        exact h (hca.trans hcb.symm)
      have hi := hsc.openSegment_subset (hc ha) (hc hb) h hab
      rw [interior_closedBall] at hi
      · have hy' := hs hy
        rw [Metric.mem_ball] at hi
        rw [Metric.mem_sphere] at hy'
        exact (hi.ne hy').elim
      · exact hr
