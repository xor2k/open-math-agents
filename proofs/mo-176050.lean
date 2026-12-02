import OMAStatements.S_mo_176050
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-- The square of the second sine mode vanishes at its interior node,
where its second derivative is twice the square of the slope of the mode. -/
theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  let k : ℝ := 2 * Real.pi
  let u : ℝ → ℝ := fun x => Real.sin (k * x)
  let du : ℝ → ℝ := fun x => Real.cos (k * x) * k
  -- adapted from `neumann_coeff_sq_even` in proofs/mo-219014.lean
  have hlinear (x : ℝ) : HasDerivAt (fun t => k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hu' (x : ℝ) : HasDerivAt u (du x) x :=
    (Real.hasDerivAt_sin (k * x)).comp x (hlinear x)
  have hdu' (x : ℝ) : HasDerivAt du ((-u x * k) * k) x :=
    ((Real.hasDerivAt_cos (k * x)).comp x (hlinear x)).mul_const k
  have hu : OMA.S_mo_176050.IsDirichletEigenfunction u := by
    refine ⟨?_, ?_, ?_, ?_, -(k ^ 2), ?_⟩
    · exact (contDiff_const.mul contDiff_id).sin
    · simp [u]
    · simp [u, k, Real.sin_two_pi]
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      change Real.sin (k * (1 / 4)) ≠ 0
      rw [show k * (1 / 4) = Real.pi / 2 by dsimp [k]; ring, Real.sin_pi_div_two]
      norm_num
    · intro x _
      rw [show deriv u = du from funext fun t => (hu' t).deriv, (hdu' x).deriv]
      ring
  refine ⟨u, u, hu, hu, ?_⟩
  rintro ⟨_, _, _, _, μ, hμ⟩
  have hprod :
      deriv (fun x => u x * u x) = fun x => du x * u x + u x * du x :=
    funext fun x => ((hu' x).mul (hu' x)).deriv
  have hprod' (x : ℝ) :
      HasDerivAt (fun t => du t * u t + u t * du t)
        (((-u x * k) * k * u x + du x * du x) +
          (du x * du x + u x * ((-u x * k) * k))) x :=
    ((hdu' x).mul (hu' x)).add ((hu' x).mul (hdu' x))
  have hmid : k * (1 / 2) = Real.pi := by dsimp [k]; ring
  have hzero : u (1 / 2) = 0 := by
    change Real.sin (k * (1 / 2)) = 0
    rw [hmid, Real.sin_pi]
  have hslope : du (1 / 2) = -k := by
    change Real.cos (k * (1 / 2)) * k = -k
    rw [hmid, Real.cos_pi, neg_one_mul]
  have heq := hμ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hprod, (hprod' _).deriv] at heq
  simp only [hzero, hslope, neg_zero, zero_mul, mul_zero, zero_add, add_zero] at heq
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  nlinarith [mul_pos hk hk]
