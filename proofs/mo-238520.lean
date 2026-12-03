import OMAStatements.S_mo_238520

open OMA.S_mo_238520

private lemma deriv_L_v (R k u v : ℝ) :
    deriv (fun w => L R k u w) v = 6 * v := by
  have h1 : HasDerivAt (fun w : ℝ => 3 * w ^ 2) (3 * (2 * v)) v := by
    simpa using (hasDerivAt_pow 2 v).const_mul 3
  have h2 : HasDerivAt (fun _ : ℝ => (R / 2) * u ^ 2 - (k / 4) * u ^ 4) 0 v :=
    hasDerivAt_const v _
  have h : HasDerivAt (fun w => L R k u w) (3 * (2 * v) + 0) v :=
    (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      simp only [L, Pi.add_apply]; ring)
  rw [h.deriv]
  ring

private lemma deriv_L_u (R k u v : ℝ) :
    deriv (fun w => L R k w v) u = R * u - k * u ^ 3 := by
  have h1 : HasDerivAt (fun _ : ℝ => 3 * v ^ 2) 0 u := hasDerivAt_const u _
  have h2 : HasDerivAt (fun w : ℝ => (R / 2) * w ^ 2) ((R / 2) * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul (R / 2)
  have h3 : HasDerivAt (fun w : ℝ => (k / 4) * w ^ 4) ((k / 4) * (4 * u ^ 3)) u := by
    simpa using (hasDerivAt_pow 4 u).const_mul (k / 4)
  have h : HasDerivAt (fun w => L R k w v) (0 + (R / 2) * (2 * u) - (k / 4) * (4 * u ^ 3)) u :=
    ((h1.add h2).sub h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      simp only [L, Pi.add_apply, Pi.sub_apply])
  rw [h.deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hφ
  have h_inner : (fun t => deriv (fun v => L R k (φ t) v) (deriv φ t)) = fun t => 6 * deriv φ t := by
    ext t
    exact deriv_L_v R k (φ t) (deriv φ t)
  rw [h_inner, deriv_const_mul _ hφ, deriv_L_u]
  ring
