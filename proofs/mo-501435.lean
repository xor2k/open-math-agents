import OMAStatements.S_mo_501435

open Set MeasureTheory OMA.S_mo_501435

private theorem const_subgradImage_volume (c : ℝ) (E : Set (Point 1)) :
    volume (subgradImage univ (fun _ => c) E) = 0 := by
  apply measure_mono_null (t := ({0} : Set (Point 1))) _ (measure_singleton 0)
  rintro p ⟨x, _, hp⟩
  have hp_self : inner ℝ p p ≤ 0 := by
    have h := hp (x + p) (mem_univ _)
    rwa [add_sub_cancel_left, add_le_iff_nonpos_right] at h
  exact mem_singleton_iff.mpr
    ((inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hp_self real_inner_self_nonneg))

/-- The whole space has empty frontier, so the boundary inequality gives no
comparison between distinct constants, whose Aleksandrov measures both vanish. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501435.main) := by
  intro h
  have hle : (1 : ℝ) ≤ 0 :=
    h 1 (by decide) univ isOpen_univ 0 (fun _ => 1) (fun _ => 0)
      (convexOn_const 1 convex_univ) (convexOn_const 0 convex_univ)
      continuous_const.continuousOn continuous_const.continuousOn
      (by simp [frontier_univ])
      0 0 volume inferInstance inferInstance inferInstance
      (fun E _ _ => by simp [const_subgradImage_volume])
      (fun E _ _ => by simp [const_subgradImage_volume])
      (Measure.AbsolutelyContinuous.zero _) (Measure.AbsolutelyContinuous.zero _)
      (by simpa only [Measure.restrict_univ] using
        Measure.AbsolutelyContinuous.refl (volume : Measure (Point 1)))
      (by simp) 0 (mem_univ _)
  exact (not_le_of_gt zero_lt_one) hle
