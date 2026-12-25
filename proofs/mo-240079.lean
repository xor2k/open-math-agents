import OMAStatements.S_mo_240079

/-!
Source: https://mathoverflow.net/questions/240079
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_240079.main := by
  intro k hk
  have hmat : OMA.S_mo_240079.matST k = !![0, -1; 1, k] := by
    simp [OMA.S_mo_240079.matST, OMA.S_mo_240079.matS]
  have hdet : (OMA.S_mo_240079.matST k).det = 1 := by
    rw [hmat, Matrix.det_fin_two_of]
    ring
  have htr : (OMA.S_mo_240079.matST k).trace = k := by
    rw [hmat, Matrix.trace_fin_two_of]
    ring
  have hkR : (3 : ℝ) ≤ |(k : ℝ)| := by
    have : (3 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast hk
    simpa [Int.cast_abs] using this
  have hsq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := by
    rw [sq_abs]
  have hdisc_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 4 := by
    nlinarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((k : ℝ) ^ 2 - 4) :=
    Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_sq : Real.sqrt ((k : ℝ) ^ 2 - 4) ^ 2 = (k : ℝ) ^ 2 - 4 :=
    Real.sq_sqrt hdisc_pos.le
  have hlam_gt_one : 1 < OMA.S_mo_240079.stretchFactor k := by
    unfold OMA.S_mo_240079.stretchFactor
    linarith
  have hlog_pos : 0 < Real.log (OMA.S_mo_240079.stretchFactor k) :=
    Real.log_pos hlam_gt_one
  have hchar : (OMA.S_mo_240079.stretchFactor k) ^ 2 - |(k : ℝ)| * OMA.S_mo_240079.stretchFactor k + 1 = 0 := by
    unfold OMA.S_mo_240079.stretchFactor
    nlinarith
  have hinv : (OMA.S_mo_240079.stretchFactor k)⁻¹ = (|(k : ℝ)| - Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    have hprod : OMA.S_mo_240079.stretchFactor k * ((|(k : ℝ)| - Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2) = 1 := by
      unfold OMA.S_mo_240079.stretchFactor
      nlinarith
    exact hprod
  have hgauss :
      (∫ x : ℝ, Real.exp (-((((OMA.S_mo_240079.matST k).trace : ℝ) ^ 2 - 4) * x ^ 2))) =
        Real.sqrt (Real.pi / (((OMA.S_mo_240079.matST k).trace : ℝ) ^ 2 - 4)) := by
    rw [htr]
    simpa [neg_mul] using integral_gaussian ((k : ℝ) ^ 2 - 4)
  exact ⟨hdet, htr, hlam_gt_one, hlog_pos, hchar, hinv, hgauss⟩
