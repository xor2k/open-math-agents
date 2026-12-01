import OMAStatements.S_mo_389304

open scoped NNReal
open OMA.S_mo_389304 (orbitNorm)

theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M hzero hadd _ hbound
  have orbit_bound (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ M * ‖x‖ :=
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg x))
  have bounded (x : X) : BddAbove (Set.range fun t : ℝ≥0 => ‖T t x‖) :=
    ⟨M * ‖x‖, Set.forall_mem_range.mpr (orbit_bound x)⟩
  have le_orbit (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ orbitNorm T x :=
    le_ciSup (bounded x) t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨by simpa only [hzero, ContinuousLinearMap.id_apply] using le_orbit x 0,
      ciSup_le (orbit_bound x)⟩
  · intro x y
    apply ciSup_le
    intro t
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_orbit x t) (le_orbit y t))
  · intro a x
    by_cases ha : a = 0
    · simp [ha, orbitNorm]
    · simp only [orbitNorm, map_smul, norm_smul]
      simpa only [OrderIso.mulLeft₀_apply] using
        ((OrderIso.mulLeft₀ ‖a‖ (norm_pos_iff.mpr ha)).map_ciSup (bounded x)).symm
  · intro t x
    apply ciSup_le
    intro s
    -- The orbit of T t x is the part of the orbit of x from time t onward.
    simpa only [hadd s t, ContinuousLinearMap.comp_apply] using le_orbit x (s + t)
  · intro p hdom hcontract x
    exact ciSup_le fun t => (hdom (T t x)).trans (hcontract t x)
