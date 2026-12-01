import OMAStatements.S_mo_243472

open Filter OMA.S_mo_243472

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro h
  have hzero : IsSVD (0 : Mat 1 1) 1 0 1 := by
    simp [IsSVD]
  obtain ⟨u, d, v, _, _, _, hsvd, _, hd, _⟩ := h 1 1 0 1 1 0 1 hzero
  have habs : (fun t => d t 0 0) =ᶠ[nhds 0] (abs : ℝ → ℝ) := by
    filter_upwards [hsvd] with t ht
    obtain ⟨hu, hv, _, hnonneg, hfac⟩ := ht
    have abs_entry {M : Mat 1 1} (hM : M.transpose * M = 1) : |M 0 0| = 1 := by
      have hsquare : (M 0 0) ^ 2 = (1 : ℝ) ^ 2 := by
        simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun hM 0) 0
      simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsquare
    have hentry : t = u t 0 0 * d t 0 0 * v t 0 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hfac 0) 0
    simpa [abs_mul, abs_entry hu, abs_entry hv, abs_of_nonneg (hnonneg 0 0)] using
      (congrArg abs hentry).symm
  obtain ⟨a, _, hderiv, _⟩ := hd 0 0
  exact not_differentiableAt_abs_zero (hderiv.congr_of_eventuallyEq habs.symm).differentiableAt
