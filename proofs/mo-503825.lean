import OMAStatements.S_mo_503825

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v hu hv hdu hdv x
  have hu' (y : ℝ) : HasDerivAt u (deriv u y) y := (hu y).hasDerivAt
  have hv' (y : ℝ) : HasDerivAt v (deriv v y) y := (hv y).hasDerivAt
  have hfirst : deriv (u * v) = deriv u * v + u * deriv v := by
    funext y
    exact ((hu' y).mul (hv' y)).deriv
  have hsecond : deriv (deriv (u * v)) =
      fun y => 2 * (deriv u y * deriv v y) - 2 * (u y * v y) := by
    rw [hfirst]
    funext y
    have h := (((hdu y).mul (hv' y)).add ((hu' y).mul (hdv y))).deriv
    rw [h]
    ring
  have hthird : deriv (fun y => 2 * (deriv u y * deriv v y) - 2 * (u y * v y)) x = _ :=
    ((((hdu x).mul (hdv x)).const_mul 2).sub (((hu' x).mul (hv' x)).const_mul 2)).deriv
  rw [hsecond, hthird, hfirst]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring
