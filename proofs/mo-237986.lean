import OMAStatements.S_mo_237986

open OMA.S_mo_237986

private lemma hasDerivAt_L (x : ℝ) : HasDerivAt L (Real.exp (2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (Real.exp (2 * x) * 2) x :=
    HasDerivAt.exp h1
  have h3 : HasDerivAt L ((Real.exp (2 * x) * 2) / 2) x :=
    h2.div_const 2
  have h4 : (Real.exp (2 * x) * 2) / 2 = Real.exp (2 * x) := by ring
  rwa [h4] at h3

private lemma deriv_L_eq : deriv L = fun x : ℝ => Real.exp (2 * x) := by
  ext x
  exact (hasDerivAt_L x).deriv

private lemma hasDerivAt_deriv_L (x : ℝ) :
    HasDerivAt (deriv L) (2 * Real.exp (2 * x)) x := by
  rw [deriv_L_eq]
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  convert (HasDerivAt.exp h1) using 1
  ring

private lemma deriv_deriv_L_eq (x : ℝ) :
    deriv (deriv L) x = 2 * Real.exp (2 * x) :=
  (hasDerivAt_deriv_L x).deriv

private lemma hasDerivAt_R (x : ℝ) : HasDerivAt R (Real.exp (-2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-2 * y)) (Real.exp (-2 * x) * (-2)) x :=
    HasDerivAt.exp h1
  have h3 : HasDerivAt R (0 - (Real.exp (-2 * x) * (-2)) / 2) x :=
    (hasDerivAt_const x 1).sub (h2.div_const 2)
  have h4 : 0 - (Real.exp (-2 * x) * (-2)) / 2 = Real.exp (-2 * x) := by ring
  rwa [h4] at h3

private lemma deriv_R_eq : deriv R = fun x : ℝ => Real.exp (-2 * x) := by
  ext x
  exact (hasDerivAt_R x).deriv

private lemma hasDerivAt_deriv_R (x : ℝ) :
    HasDerivAt (deriv R) (-2 * Real.exp (-2 * x)) x := by
  rw [deriv_R_eq]
  have h1 : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  convert (HasDerivAt.exp h1) using 1
  ring

private lemma deriv_deriv_R_eq (x : ℝ) :
    deriv (deriv R) x = -2 * Real.exp (-2 * x) :=
  (hasDerivAt_deriv_R x).deriv

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deriv_deriv_L_eq]
    unfold L
    ring
  · rw [deriv_deriv_R_eq]
    unfold R
    ring
  · unfold L R
    norm_num
  · rw [deriv_L_eq, deriv_R_eq]
    norm_num
  · rw [deriv_deriv_L_eq]
    norm_num
  · rw [deriv_deriv_R_eq]
    norm_num
