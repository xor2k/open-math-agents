import OMAStatements.S_mo_513505

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h x hx y hy u v hu hv huv
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  rw [mem_closedBall, dist_eq_norm] at hx hy
  have hw : u * s + v * t ∈ Icc a b :=
    convex_Icc a b hs ht hu hv huv
  refine ⟨u * s + v * t, hw, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  calc
    ‖u • x + v • y - C (u * s + v * t)‖ =
        ‖(u • (x - C s) + v • (y - C t)) +
          (u • C s + v • C t - C (u * s + v * t))‖ := by
      rw [smul_sub, smul_sub]
      congr 1
      abel
    _ ≤ ‖u • (x - C s) + v • (y - C t)‖ +
          ‖u • C s + v • C t - C (u * s + v * t)‖ := norm_add_le _ _
    _ ≤ (u * r s + v * r t) + ‖u • C s + v • C t - C (u * s + v * t)‖ := by
      apply add_le_add_left
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ ≤ r (u * s + v * t) := by
      rw [add_comm]
      exact le_sub_iff_add_le.mp (h s hs t ht u v hu hv huv)
