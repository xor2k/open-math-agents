import OMAStatements.S_mo_268118
open OMA.S_mo_268118
open Filter Topology

namespace BesselSubstitution

lemma cpow_derivative {t : ℂ} (ht : t ∈ Complex.slitPlane) (r : ℂ) :
    HasDerivAt (fun u : ℂ => u ^ r) (r * t ^ r / t) t := by
  have h := (hasDerivAt_id t).cpow_const (c := r) ht
  simpa only [id_eq, mul_one, Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero ht),
    Complex.cpow_one, mul_div_assoc] using h

lemma weight_derivative (b p α : ℂ) (hp : p ≠ 0) {t : ℂ}
    (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => u ^ α * Complex.exp (-(b * u ^ p / p)))
      ((α - b * t ^ p) * (t ^ α * Complex.exp (-(b * t ^ p / p))) / t) t := by
  have harg := (((cpow_derivative ht p).const_mul b).div_const p).neg
  have hexp : HasDerivAt (fun u : ℂ => Complex.exp (-(b * u ^ p / p)))
      (Complex.exp (-(b * t ^ p / p)) * (-(b * t ^ p) / t)) t := by
    convert! harg.cexp using 1
    simp only [Pi.neg_apply]
    field_simp [hp, Complex.slitPlane_ne_zero ht]
  convert! (cpow_derivative ht α).mul hexp using 1
  simp only [div_eq_mul_inv]
  ring

lemma cpow_double {x : ℂ} (hx : x ≠ 0) (r : ℂ) : x ^ (2 * r) = (x ^ r) ^ 2 := by
  rw [two_mul, Complex.cpow_add _ _ hx, pow_two]

end BesselSubstitution

theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by
  intro a b c d p q x f hp hq hx hf
  dsimp only
  let α : ℂ := (1 - a) / 2
  let Z : ℂ → ℂ := fun t => t ^ q
  let w : ℂ → ℂ := fun t => t ^ α * Complex.exp (-(b * t ^ p / p))
  let y : ℂ → ℂ := fun t => w t * f (Z t)
  let A : ℂ → ℂ := fun t => α - b * t ^ p
  let J : ℂ → ℂ := fun t => q * Z t * deriv f (Z t)
  let G : ℂ → ℂ := fun t => A t * f (Z t) + J t
  let K : ℂ := -(b * p * x ^ p) * f (Z x) + A x * J x + q * J x +
    q ^ 2 * Z x ^ 2 * deriv (deriv f) (Z x)
  have hx0 := Complex.slitPlane_ne_zero hx
  have hw (t : ℂ) (ht : t ∈ Complex.slitPlane) :
      HasDerivAt w (A t * w t / t) t :=
    BesselSubstitution.weight_derivative b p α hp ht
  have hZ (t : ℂ) (ht : t ∈ Complex.slitPlane) :
      HasDerivAt Z (q * Z t / t) t :=
    BesselSubstitution.cpow_derivative ht q
  have hy (t : ℂ) (ht : t ∈ Complex.slitPlane)
      (hft : DifferentiableAt ℂ f (Z t)) :
      HasDerivAt y (w t * G t / t) t := by
    convert! (hw t ht).mul (hft.hasDerivAt.comp t (hZ t ht)) using 1
    dsimp only [G, J, Function.comp_apply]
    simp only [div_eq_mul_inv]
    ring
  have hf1 : DifferentiableAt ℂ f (Z x) :=
    hf.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℂ (deriv f) (Z x) := by
    have hc : ContDiffAt ℂ 1 (fderiv ℂ f) (Z x) :=
      hf.fderiv_right (by norm_num)
    simpa only [fderiv_apply_one_eq_deriv] using
      (hc.differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (c := (1 : ℂ)))
  have heq : deriv y =ᶠ[𝓝 x] fun t => w t * G t / t := by
    have hs : ∀ᶠ t in 𝓝 x, t ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds hx
    have hc : ∀ᶠ t in 𝓝 x, ContDiffAt ℂ 2 f (Z t) :=
      (hZ x hx).continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [hs, hc] with t ht hft
    exact (hy t ht (hft.differentiableAt (by norm_num))).deriv
  have hA : HasDerivAt A (-(b * p * x ^ p) / x) x := by
    convert! ((BesselSubstitution.cpow_derivative hx p).const_mul b).const_sub α using 1
    simp only [div_eq_mul_inv]
    ring
  have hF : HasDerivAt (fun t => f (Z t)) (J x / x) x := by
    convert! hf1.hasDerivAt.comp x (hZ x hx) using 1
    dsimp only [J]
    simp only [div_eq_mul_inv]
    ring
  have hJ : HasDerivAt J
      ((q * J x + q ^ 2 * Z x ^ 2 * deriv (deriv f) (Z x)) / x) x := by
    convert! ((hZ x hx).const_mul q).mul (hfd.hasDerivAt.comp x (hZ x hx)) using 1
    dsimp only [J, Function.comp_apply]
    simp only [div_eq_mul_inv]
    ring
  have hG : HasDerivAt G (K / x) x := by
    convert! (hA.mul hF).add hJ using 1
    dsimp only [K]
    simp only [div_eq_mul_inv]
    ring
  have hW : HasDerivAt (fun t => w t * G t) (w x * (A x * G x + K) / x) x := by
    convert! (hw x hx).mul hG using 1
    simp only [div_eq_mul_inv]
    ring
  have hy1 : x * deriv y x = w x * G x := by
    rw [(hy x hx hf1).deriv]
    field_simp
  have hy2 : x ^ 2 * deriv (deriv y) x = w x * ((A x - 1) * G x + K) := by
    have hh := (hW.div (hasDerivAt_id x) hx0).congr_of_eventuallyEq heq
    rw [hh.deriv]
    change x ^ 2 * ((w x * (A x * G x + K) / x * x - w x * G x * 1) / x ^ 2) = _
    field_simp
    ring
  change x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
      (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
    Z x ^ 2 * deriv (deriv f) (Z x) + Z x * deriv f (Z x) +
      ((d * Z x ^ 2 + c - α ^ 2) / q ^ 2) * f (Z x) = 0
  rw [show x * (a + 2 * b * x ^ p) * deriv y x =
    (a + 2 * b * x ^ p) * (x * deriv y x) by ring, hy1, hy2,
    BesselSubstitution.cpow_double hx0 q, BesselSubstitution.cpow_double hx0 p]
  change _ + _ + (c + d * Z x ^ 2 + b * (a + p - 1) * x ^ p + b ^ 2 * (x ^ p) ^ 2) *
    (w x * f (Z x)) = 0 ↔ _
  have hidentity :
      w x * ((A x - 1) * G x + K) + (a + 2 * b * x ^ p) * (w x * G x) +
        (c + d * Z x ^ 2 + b * (a + p - 1) * x ^ p + b ^ 2 * (x ^ p) ^ 2) *
          (w x * f (Z x)) =
      (w x * q ^ 2) * (Z x ^ 2 * deriv (deriv f) (Z x) + Z x * deriv f (Z x) +
        ((d * Z x ^ 2 + c - α ^ 2) / q ^ 2) * f (Z x)) := by
    have ha : a = 1 - 2 * α := by
      dsimp only [α]
      ring
    rw [ha]
    dsimp only [A, G, K, J]
    field_simp
    ring
  have hw0 : w x ≠ 0 := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hx0]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [hidentity, mul_eq_zero]
  simp [mul_ne_zero hw0 (pow_ne_zero 2 hq)]
