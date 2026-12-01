import OMAStatements.S_arxiv_2102_09040

open OMA.S_arxiv_2102_09040 unitInterval

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz hclosed
  have hproj (t : I) : (liftedAngle γ z hz t : Real.Angle) = direction γ z hz t :=
    congrFun ((AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
      (direction γ z hz) (γ 0 - z).arg rfl) t
  have hdir : direction γ z hz 0 = direction γ z hz 1 := by
    change ((γ 0 - z).arg : Real.Angle) = ((γ 1 - z).arg : Real.Angle)
    rw [hclosed]
  have hzero : (windingAngle γ z hz : Real.Angle) = 0 := by
    rw [windingAngle, Real.Angle.coe_sub, hproj 1, hproj 0, hdir, sub_self]
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hzero
  exact ⟨k, by simpa only [zsmul_eq_mul, mul_comm] using hk.symm⟩
