import OMAStatements.S_mo_223016

noncomputable section

namespace RotatingCounterexample

open OMA.S_mo_223016

private def f (p : V) : ℝ :=
  1 + (p.2.1 * Real.cos p.1 + p.2.2 * Real.sin p.1) ^ 2

private def field (t : ℝ) : V :=
  (0, Real.cos t, Real.sin t)

private theorem trigNorm (t : ℝ) :
    Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq t

private theorem fSmooth : ContDiff ℝ ⊤ f := by
  have ht : ContDiff ℝ ⊤ (fun p : V => p.1) := contDiff_fst
  have hx : ContDiff ℝ ⊤ (fun p : V => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ⊤ (fun p : V => p.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_const.add (((hx.mul ht.cos).add (hy.mul ht.sin)).pow 2)

private theorem fieldSmooth : ContDiff ℝ ⊤ field :=
  contDiff_const.prodMk (contDiff_id.cos.prodMk contDiff_id.sin)

private theorem lineEq (t x y : ℝ) :
    (fun s : ℝ => f (t, s * x, s * y)) =
      fun s => 1 + (s * (x * Real.cos t + y * Real.sin t)) ^ 2 := by
  funext s
  change 1 + (s * x * Real.cos t + s * y * Real.sin t) ^ 2 = _
  ring

private theorem lineDeriv (c : ℝ) :
    deriv (fun s : ℝ => 1 + (s * c) ^ 2) = fun s => 2 * c ^ 2 * s := by
  funext s
  have h := ((((hasDerivAt_id' (x := s)).mul_const c).pow 2).const_add 1)
  calc
    _ = (2 : ℝ) * (s * c) ^ (2 - 1 : ℕ) * (1 * c) := h.deriv
    _ = _ := by norm_num <;> ring

private theorem kEq (t : ℝ) (a b : V) :
    K f t a b =
      -(2 * ((a.1 * b.2.1 - b.1 * a.2.1) * Real.cos t +
        (a.1 * b.2.2 - b.1 * a.2.2) * Real.sin t) ^ 2) := by
  unfold K
  rw [lineEq, lineDeriv]
  rw [((hasDerivAt_id' (x := (0 : ℝ))).const_mul _).deriv, mul_one]

private theorem axisK (t : ℝ) (v : V) :
    K f t axis v = -(2 * (v.2.1 * Real.cos t + v.2.2 * Real.sin t) ^ 2) := by
  simp [kEq, axis]

private theorem fieldK (t : ℝ) : K f t axis (field t) = -2 := by
  rw [axisK]
  change -(2 * (Real.cos t * Real.cos t + Real.sin t * Real.sin t) ^ 2) = -2
  rw [← pow_two, ← pow_two, trigNorm]
  norm_num

private theorem curvatureBound (t : ℝ) (a b : V) (hab : frame a b) :
    -2 ≤ K f t a b := by
  let m := a.1 * b.2.1 - b.1 * a.2.1
  let n := a.1 * b.2.2 - b.1 * a.2.2
  let q := a.2.1 * b.2.2 - b.2.1 * a.2.2
  have hnorm : m ^ 2 + n ^ 2 + q ^ 2 = 1 := calc
    m ^ 2 + n ^ 2 + q ^ 2 = dot a a * dot b b - dot a b ^ 2 := by
      dsimp [m, n, q, dot]
      ring
    _ = 1 := by rw [hab.1, hab.2.1, hab.2.2]; norm_num
  have hrot :
      (m * Real.cos t + n * Real.sin t) ^ 2 +
          (m * Real.sin t - n * Real.cos t) ^ 2 = m ^ 2 + n ^ 2 := calc
    _ = (m ^ 2 + n ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = _ := by rw [trigNorm, mul_one]
  rw [kEq]
  change -2 ≤ -(2 * (m * Real.cos t + n * Real.sin t) ^ 2)
  nlinarith only [hnorm, hrot, sq_nonneg q, sq_nonneg (m * Real.sin t - n * Real.cos t)]

private theorem fieldLeast (t : ℝ) : least f t (field t) := by
  constructor
  · simp [frame, axis, field, dot, ← pow_two]
  · intro a b hab
    rw [fieldK]
    exact curvatureBound t a b hab

theorem counterexample : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro h
  have hpos (p : V) : 0 < f p := by
    unfold f
    positivity
  have haxis (t : ℝ) : f (t, 0, 0) = 1 := by simp [f]
  have hderiv (t x y : ℝ) : deriv (fun s : ℝ => f (t, s * x, s * y)) 0 = 0 := by
    simp only [lineEq, lineDeriv, mul_zero]
  obtain ⟨v, hv⟩ := h f fSmooth hpos haxis hderiv ⟨field, fieldSmooth, fieldLeast⟩
  have ht : v.1 = 0 := by simpa [dot, axis] using (hv 0).1.2.2
  have hn := (hv 0).1.2.1
  simp [dot, ht, ← pow_two] at hn
  have hx := (hv 0).2 axis (field 0) (fieldLeast 0).1
  rw [fieldK, axisK] at hx
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at hx
  have hy := (hv (Real.pi / 2)).2 axis (field (Real.pi / 2)) (fieldLeast (Real.pi / 2)).1
  rw [fieldK, axisK, Real.cos_pi_div_two, Real.sin_pi_div_two] at hy
  simp only [mul_zero, mul_one, zero_add] at hy
  nlinarith only [hn, hx, hy]

end RotatingCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) :=
  RotatingCounterexample.counterexample
