import OMAStatements.S_arxiv_1905_03369

open OMA.S_arxiv_1905_03369
open scoped ContDiff

private lemma dx_eq_fderiv {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    dx q x t = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) (1, 0) := by
  have hline : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hdiff := (contDiff_infty_iff_fderiv.mp hq).1 (x, t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x hline).deriv

private lemma dt_eq_fderiv {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    dt q x t = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) (0, 1) := by
  have hline : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hdiff := (contDiff_infty_iff_fderiv.mp hq).1 (x, t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv

-- The evaluation of the Fréchet derivative in a coordinate direction is smooth (mo-231626).
private lemma contDiff_partial {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun r : ℝ × ℝ => q r.1 r.2) p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (contDiff_infty_iff_fderiv.mp hq).2

private lemma dx_dt_comm {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    dt (dx q) x t = dx (dt q) x t := by
  let f : ℝ × ℝ → ℝ := fun p => q p.1 p.2
  have hf' := (contDiff_infty_iff_fderiv.mp hq).2
  have hdiff := (contDiff_infty_iff_fderiv.mp hf').1 (x, t)
  have heval (v : ℝ × ℝ) :
      HasFDerivAt (fun p => fderiv ℝ f p v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (x, t))) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, t) hdiff.hasFDerivAt
  have hx : dx q = fun y s => fderiv ℝ f (y, s) (1, 0) :=
    funext fun y => funext (dx_eq_fderiv hq y)
  have ht : dt q = fun y s => fderiv ℝ f (y, s) (0, 1) :=
    funext fun y => funext (dt_eq_fderiv hq y)
  rw [hx, ht, dt_eq_fderiv (contDiff_partial hq (1, 0)),
    dx_eq_fderiv (contDiff_partial hq (0, 1)), (heval (1, 0)).fderiv, (heval (0, 1)).fderiv]
  exact second_derivative_symmetric
    (fun p => ((contDiff_infty_iff_fderiv.mp hq).1 p).hasFDerivAt) hdiff.hasFDerivAt (0, 1) (1, 0)

private lemma hasDerivAt_dx {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun y => q y t) (dx q x t) x := by
  apply DifferentiableAt.hasDerivAt
  have hline : DifferentiableAt ℝ (fun y : ℝ => (y, t)) x := by fun_prop
  exact ((contDiff_infty_iff_fderiv.mp hq).1 (x, t)).comp x hline

private lemma hasDerivAt_dt {q : ℝ → ℝ → ℝ}
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun s => q x s) (dt q x t) t := by
  apply DifferentiableAt.hasDerivAt
  have hline : DifferentiableAt ℝ (fun s : ℝ => (x, s)) t := by fun_prop
  exact ((contDiff_infty_iff_fderiv.mp hq).1 (x, t)).comp t hline

private lemma dxxx_eq_dx {q : ℝ → ℝ → ℝ} (x t : ℝ) :
    dxxx q x t = dx (dx (dx q)) x t := by
  simp only [dxxx, dx, iteratedDeriv_succ, iteratedDeriv_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hmk
  let qx := dx q
  let qxx := dx qx
  let qxxx := dx qxx
  let qxxxx := dx qxxx
  have smooth_dx {f : ℝ → ℝ → ℝ}
      (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)) :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => dx f p.1 p.2) := by
    simpa only [dx_eq_fderiv hf] using contDiff_partial hf (1, 0)
  have hqx := smooth_dx hq
  have hqxx := smooth_dx hqx
  have hqxxx := smooth_dx hqxx
  have hqt : ContDiff ℝ ∞ (fun p : ℝ × ℝ => dt q p.1 p.2) := by
    simpa only [dt_eq_fderiv hq] using contDiff_partial hq (0, 1)
  have miura (c : ℝ) (hc : c ^ 2 = 1) :
      IsKdV (fun x t => q x t ^ 2 + c * qx x t) := by
    intro x t
    let u : ℝ → ℝ → ℝ := fun y s => q y s ^ 2 + c * qx y s
    have hux (y : ℝ) : HasDerivAt (fun z => u z t)
        (2 * (q y t * qx y t) + c * qxx y t) y := by
      refine (((hasDerivAt_dx hq y t).fun_pow 2).add
        ((hasDerivAt_dx hqx y t).const_mul c)).congr_deriv ?_
      ring
    have huxx (y : ℝ) : HasDerivAt (fun z => dx u z t)
        (2 * qx y t ^ 2 + 2 * (q y t * qxx y t) + c * qxxx y t) y := by
      rw [show (fun z => dx u z t) = _ from funext fun z => (hux z).deriv]
      refine ((((hasDerivAt_dx hq y t).fun_mul (hasDerivAt_dx hqx y t)).const_mul 2).add
        ((hasDerivAt_dx hqxx y t).const_mul c)).congr_deriv ?_
      ring
    have huxxx : HasDerivAt (fun z => dx (dx u) z t)
        (6 * qx x t * qxx x t + 2 * q x t * qxxx x t + c * qxxxx x t) x := by
      rw [show (fun z => dx (dx u) z t) = _ from funext fun z => (huxx z).deriv]
      refine (((((hasDerivAt_dx hqx x t).fun_pow 2).const_mul 2).add
        (((hasDerivAt_dx hq x t).fun_mul (hasDerivAt_dx hqxx x t)).const_mul 2)).add
        ((hasDerivAt_dx hqxxx x t).const_mul c)).congr_deriv ?_
      ring
    have hut : HasDerivAt (fun s => u x s) (2 * q x t * dt q x t + c * dx (dt q) x t) t := by
      rw [← dx_dt_comm hq x t]
      refine (((hasDerivAt_dt hq x t).fun_pow 2).add
        ((hasDerivAt_dt hqx x t).const_mul c)).congr_deriv ?_
      ring
    have hres (y : ℝ) : dt q y t - 6 * q y t ^ 2 * qx y t + qxxx y t = 0 := by
      simpa only [dxxx_eq_dx] using hmk y t
    have hnonlinear : HasDerivAt (fun y => 6 * q y t ^ 2 * qx y t)
        (12 * q x t * qx x t ^ 2 + 6 * q x t ^ 2 * qxx x t) x := by
      refine ((((hasDerivAt_dx hq x t).fun_pow 2).const_mul 6).fun_mul
        (hasDerivAt_dx hqx x t)).congr_deriv ?_
      ring
    have hresx : dx (dt q) x t - (12 * q x t * qx x t ^ 2 + 6 * q x t ^ 2 * qxx x t) +
        qxxxx x t = 0 := by
      have hd := ((hasDerivAt_dx hqt x t).sub hnonlinear).add (hasDerivAt_dx hqxxx x t)
      change HasDerivAt (fun y => dt q y t - 6 * q y t ^ 2 * qx y t + qxxx y t) _ x at hd
      rw [funext hres] at hd
      exact hd.unique (hasDerivAt_const x 0)
    -- The KdV residual is (2q + c ∂ₓ) applied to the mKdV residual when c² = 1.
    change dt u x t - 6 * u x t * dx u x t + dxxx u x t = 0
    rw [dxxx_eq_dx, show dt u x t = _ from hut.deriv,
      show dx u x t = _ from (hux x).deriv, show dx (dx (dx u)) x t = _ from huxxx.deriv]
    change _ - 6 * (q x t ^ 2 + c * qx x t) * _ + _ = 0
    linear_combination 2 * q x t * hres x + c * hresx - 6 * qx x t * qxx x t * hc
  constructor
  · simpa only [neg_one_mul, sub_eq_add_neg] using miura (-1) (by norm_num)
  · simpa only [one_mul] using miura 1 (by norm_num)
