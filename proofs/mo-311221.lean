import OMAStatements.S_mo_311221

open OMA.S_mo_311221

namespace OMA
namespace TaylorOrbit

private abbrev Plane := Fin 2 → ℝ

private def metric (_ : Plane) : Matrix (Fin 2) (Fin 2) ℝ := 1

private def dot (q v : Plane) : ℝ := q 0 * v 0 + q 1 * v 1

/-- The radial potential has first, second and third radial-profile derivatives equal to one
at the unit circle when the radial variable is half the squared radius. -/
private noncomputable def potential (q : Plane) : ℝ :=
  Real.exp ((dot q q - 1) / 2)

private theorem smoothPotential : ContDiff ℝ ⊤ potential := by
  unfold potential dot
  fun_prop

private theorem alongLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p w : E} {a : ℝ} (hF : DifferentiableAt ℝ F p)
    (h : HasDerivAt (fun t : ℝ => F (p + t • w)) a 0) :
    fderiv ℝ F p w = a := by
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hd := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hd.unique h

private theorem lineCoord (q w : Plane) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => (q + t • w) i) (w i) 0 := by
  change HasDerivAt (fun t : ℝ => q i + t * w i) (w i) 0
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (q i)

private theorem dotAlong (q v u w : Plane) :
    HasDerivAt (fun t : ℝ => dot (q + t • u) (v + t • w))
      (dot u v + dot q w) 0 := by
  convert (((lineCoord q u 0).mul (lineCoord v w 0)).add
    ((lineCoord q u 1).mul (lineCoord v w 1))) using 1 <;>
    first | rfl | (simp [dot]; ring)

private theorem potentialAlong (q u : Plane) :
    HasDerivAt (fun t : ℝ => potential (q + t • u)) (potential q * dot q u) 0 := by
  convert (((dotAlong q q u u).sub_const 1).div_const 2).exp using 1 <;>
    (try simp [potential])
  rw [show dot u q = dot q u by unfold dot; ring]
  ring

private theorem dotSingle (i : Fin 2) (q : Plane) :
    dot q (Pi.single i 1) = q i := by
  fin_cases i <;> simp [dot]

private theorem firstPartial (i : Fin 2) (q : Plane) :
    partialDeriv i potential q = potential q * q i := by
  unfold partialDeriv
  rw [alongLine (smoothPotential.differentiable (by simp) q) (potentialAlong q _), dotSingle]

private theorem secondPartial (i j : Fin 2) (q : Plane) :
    partialDeriv i (partialDeriv j potential) q =
      potential q * (q i * q j + (Pi.single i 1 : Plane) j) := by
  simp only [partialDeriv, show partialDeriv j potential = fun y => potential y * y j
    from funext (firstPartial j)]
  have hd : DifferentiableAt ℝ (fun y : Plane => potential y * y j) q := by
    unfold potential dot
    fun_prop
  have hl := (potentialAlong q (Pi.single i 1)).mul (lineCoord q (Pi.single i 1) j)
  rw [alongLine hd hl]
  simp [dotSingle]
  ring

private theorem metricPartial (i j k : Fin 2) (q : Plane) :
    partialDeriv k (fun y => metric y i j) q = 0 := by
  simp [partialDeriv, metric, fderiv_const_apply]

private theorem flatChristoffel (q : Plane) (k i j : Fin 2) :
    christoffel metric q k i j = 0 := by
  simp [christoffel, metricPartial]

private theorem smoothMetric : IsSmoothRiemannianMetric Set.univ metric := by
  refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun q _ => ⟨by simp [metric], ?_⟩⟩
  intro v hv
  simp [metric, Matrix.one_apply, Fin.sum_univ_two]
  by_contra! h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
  apply hv
  funext i
  fin_cases i <;> assumption

private theorem flatOmega (q v dx dv u w : Plane) :
    omegaG metric q v dx dv u w = dot dx w - dot dv u := by
  simp only [omegaG, metricPartial, zero_mul, Finset.sum_const_zero, add_zero]
  simp [metric, Matrix.one_apply, Fin.sum_univ_two, dot]

private noncomputable def shape (a b : ℝ) : ℝ := 1 + a + (b + a ^ 2) / 2

private noncomputable def hamiltonian (p : Plane × Plane) : ℝ :=
  potential p.1 * shape (dot p.1 p.2) (dot p.2 p.2)

private theorem taylor_eq : taylorHam2 metric potential = hamiltonian := by
  funext p
  simp [taylorHam2, riemHessian, flatChristoffel, firstPartial, secondPartial,
    Fin.sum_univ_two, Pi.single_apply, hamiltonian, shape, dot]
  ring

private theorem hamiltonianAlong (q v u w : Plane) :
    fderiv ℝ hamiltonian (q, v) (u, w) =
      potential q *
        (dot q u * shape (dot q v) (dot v v) +
          (1 + dot q v) * (dot u v + dot q w) + dot v w) := by
  have hd : DifferentiableAt ℝ hamiltonian (q, v) := by
    unfold hamiltonian shape potential dot
    fun_prop
  apply alongLine hd
  have ha := dotAlong q v u w
  have hb := dotAlong v v w w
  have h := (potentialAlong q u).mul ((ha.const_add 1).add ((hb.add (ha.pow 2)).div_const 2))
  convert h using 1 <;> first | rfl | simp [shape]
  rw [show dot w v = dot v w by unfold dot; ring]
  ring

/-- The position traverses the unit circle and the fiber vector is its unit tangent
minus half the position vector. -/
private noncomputable def orbitX (t : ℝ) : Plane := ![Real.cos t, Real.sin t]
private noncomputable def orbitDX (t : ℝ) : Plane := ![-Real.sin t, Real.cos t]
private noncomputable def orbitV (t : ℝ) : Plane :=
  ![-Real.cos t / 2 - Real.sin t, -Real.sin t / 2 + Real.cos t]
private noncomputable def orbitDV (t : ℝ) : Plane :=
  ![Real.sin t / 2 - Real.cos t, -Real.cos t / 2 - Real.sin t]

private theorem orbitDeriv (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => orbitX s i) (orbitDX t i) t ∧
    HasDerivAt (fun s => orbitV s i) (orbitDV t i) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  fin_cases i
  · refine ⟨?_, ?_⟩
    · simpa [orbitX, orbitDX] using hc
    · simpa [orbitV, orbitDV] using! ((hc.neg.div_const 2).sub hs)
  · refine ⟨?_, ?_⟩
    · simpa [orbitX, orbitDX] using hs
    · simpa [orbitV, orbitDV, sub_eq_add_neg] using! ((hs.neg.div_const 2).add hc)

private theorem orbitEquation (t : ℝ) (u w : Plane) :
    omegaG metric (orbitX t) (orbitV t) (orbitDX t) (orbitDV t) u w =
      fderiv ℝ (taylorHam2 metric potential) (orbitX t, orbitV t) (u, w) := by
  have hxx : dot (orbitX t) (orbitX t) = 1 := by
    simpa [dot, orbitX, pow_two, add_comm] using Real.sin_sq_add_cos_sq t
  have hxv : dot (orbitX t) (orbitV t) = -(1 / 2) := by
    simp [dot, orbitX, orbitV]
    linear_combination -(1 / 2) * Real.sin_sq_add_cos_sq t
  have hvv : dot (orbitV t) (orbitV t) = 5 / 4 := by
    simp [dot, orbitV]
    linear_combination (5 / 4) * Real.sin_sq_add_cos_sq t
  have hp : potential (orbitX t) = 1 := by simp [potential, hxx]
  rw [flatOmega, taylor_eq, hamiltonianAlong, hp, hxv, hvv]
  simp [shape, dot, orbitX, orbitV, orbitDX, orbitDV]
  ring

end TaylorOrbit
end OMA

open OMA.TaylorOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_311221.main := by
  refine ⟨2, Set.univ, metric, potential, orbitX, orbitV, orbitDX, orbitDV, 2 * Real.pi,
    by norm_num, smoothMetric, smoothPotential.contDiffOn, by positivity, fun _ => Set.mem_univ _,
    orbitDeriv, orbitEquation, ?_, ?_⟩
  · intro t
    constructor <;> funext i <;> fin_cases i <;>
      simp [orbitX, orbitV, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · refine ⟨0, Real.pi, ?_⟩
    intro h
    have h0 := congrArg (fun p : Plane × Plane => p.1 0) h
    norm_num [orbitX, Real.cos_pi] at h0
