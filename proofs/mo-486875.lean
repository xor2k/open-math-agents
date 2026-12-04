import OMAStatements.S_mo_486875

open OMA.S_mo_486875

lemma exp_substitution_identity (u : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u)) (x : ℝ) :
    Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
        deriv (fun t => Real.exp (u t)) x ^ 2 =
      Real.exp (u x) ^ 2 * deriv (deriv u) x := by
  have hexp (t : ℝ) :
      HasDerivAt (fun s => Real.exp (u s)) (Real.exp (u t) * deriv u t) t :=
    (hu t).hasDerivAt.exp
  have hfirst :
      deriv (fun t => Real.exp (u t)) = fun t => Real.exp (u t) * deriv u t :=
    funext fun t => (hexp t).deriv
  have hsecond :
      deriv (fun t => Real.exp (u t) * deriv u t) x =
        Real.exp (u x) * deriv u x * deriv u x +
          Real.exp (u x) * deriv (deriv u) x :=
    ((hexp x).mul (hdu x).hasDerivAt).deriv
  rw [hfirst, hsecond]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_486875.main := by
  refine ⟨exp_substitution_identity, ?_⟩
  intro c₀ c₁ x
  let u : ℝ → ℝ := fun t => c₁ * t + c₀
  have hu (t : ℝ) : HasDerivAt u c₁ t := by
    simpa [u] using (((hasDerivAt_id t).const_mul c₁).add_const c₀)
  have hfirst : deriv u = fun _ => c₁ := funext fun t => (hu t).deriv
  have hdu : Differentiable ℝ (deriv u) := by
    rw [hfirst]
    exact differentiable_const c₁
  have hsecond : deriv (deriv u) x = 0 := by
    rw [hfirst]
    exact (hasDerivAt_const x c₁).deriv
  simpa only [u, hsecond, mul_zero] using
    (exp_substitution_identity u (fun t => (hu t).differentiableAt) hdu x)
