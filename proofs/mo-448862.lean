import OMAStatements.S_mo_448862

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev _ e N hN hpos
  have hcoord (m : M) : ‖ev (e.symm m)‖ * N (e 1) = N m := by
    rw [← hN, ← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have hzero (z : ℂ) : ‖z‖ * N (e 1) = 0 ↔ z = 0 := by
    simp [hpos.ne']
  constructor
  · refine ⟨fun z => ‖z‖ * N (e 1), ⟨?_, hcoord⟩, ?_⟩
    · refine ⟨continuous_norm.mul continuous_const, ?_, hzero, ?_, ?_⟩
      · intro z
        exact mul_nonneg (norm_nonneg z) hpos.le
      · intro c z
        simp only [norm_mul, mul_assoc]
      · intro z w
        calc
          ‖z + w‖ * N (e 1) ≤ (‖z‖ + ‖w‖) * N (e 1) :=
            mul_le_mul_of_nonneg_right (norm_add_le z w) hpos.le
          _ = ‖z‖ * N (e 1) + ‖w‖ * N (e 1) := add_mul _ _ _
    · intro G hG
      funext z
      have hz : ev (e.symm (e (algebraMap ℂ A z))) = z := by simp
      change G z = ‖z‖ * N (e 1)
      rw [← hz]
      exact (hG.2 _).trans (hcoord _).symm
  · intro m
    rw [← hcoord m]
    exact hzero _
