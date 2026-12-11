import OMAStatements.S_mo_397310
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

namespace OMA.S_mo_397310.Helper

open Real

private lemma sin_pos' {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) : 0 < sin v :=
  sin_pos_of_pos_of_lt_pi hv (by linarith [pi_pos])

private lemma cos_pos' {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) : 0 < cos v :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hv'⟩

private lemma sin_lt_one' {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) : sin v < 1 := by
  rw [← sin_pi_div_two]
  exact strictMonoOn_sin ⟨by linarith [pi_pos], hv'.le⟩
    ⟨by linarith [pi_pos], le_rfl⟩ hv'

private lemma sin_inj' {v w : ℝ} (hv : 0 < v) (hv' : v < π / 2)
    (hw : 0 < w) (hw' : w < π / 2) (h : sin v = sin w) : v = w :=
  strictMonoOn_sin.injOn ⟨by linarith [pi_pos], hv'.le⟩
    ⟨by linarith [pi_pos], hw'.le⟩ h

private lemma log_tan_deriv {v : ℝ} (hv : 0 < v) (hv' : v < π / 2) :
    HasDerivAt (fun w : ℝ => log (tan (w / 2))) (1 / sin v) v := by
  have hh : 0 < v / 2 := by linarith
  have hh' : v / 2 < π / 2 := by linarith
  have hc := (cos_pos' hh hh').ne'
  have hs := (sin_pos' hh hh').ne'
  have ht := (tan_pos_of_pos_of_lt_pi_div_two hh hh').ne'
  have hd : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) v :=
    (hasDerivAt_id v).div_const 2
  have ht' : HasDerivAt (fun w : ℝ => tan (w / 2))
      (1 / cos (v / 2) ^ 2 * (1 / 2)) v := by
    change HasDerivAt (tan ∘ fun w : ℝ => w / 2)
      (1 / cos (v / 2) ^ 2 * (1 / 2)) v
    exact (hasDerivAt_tan (x := v / 2) hc).comp v hd
  have hv2 : sin v = 2 * sin (v / 2) * cos (v / 2) := by
    rw [← sin_two_mul, show 2 * (v / 2) = v by ring]
  have hcoef : 1 / sin v = (1 / cos (v / 2) ^ 2 * (1 / 2)) / tan (v / 2) := by
    rw [hv2, tan_eq_sin_div_cos]
    field_simp [hc, hs]
  rw [hcoef]
  exact ht'.log ht

private lemma vec_two (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl

private lemma form {a b u v : ℝ} (hs : sin v ≠ 0) :
    vecDot3 (diniDu a b u v) (diniDu a b u v) = a ^ 2 * sin v ^ 2 + b ^ 2 ∧
    vecDot3 (diniDu a b u v) (diniDv a u v) = a * b * cos v ^ 2 / sin v ∧
    vecDot3 (diniDv a u v) (diniDv a u v) = a ^ 2 * cos v ^ 2 / sin v ^ 2 := by
  simp only [vecDot3, diniDu, diniDv, Matrix.cons_val_zero, Matrix.cons_val_one, vec_two]
  constructor
  · linear_combination a ^ 2 * sin v ^ 2 * sin_sq_add_cos_sq u
  constructor
  · ring
  · field_simp [hs]
    linear_combination a ^ 2 * cos v ^ 2 * sin v ^ 2 * sin_sq_add_cos_sq u +
      a ^ 2 * cos v ^ 2 * sin_sq_add_cos_sq v

private lemma surface_derivs (a b u v : ℝ) (hv : 0 < v) (hv' : v < π / 2) :
    (∀ i : Fin 3, HasDerivAt (fun w => diniSurface a b w v i) (diniDu a b u v i) u) ∧
    (∀ i : Fin 3, HasDerivAt (fun w => diniSurface a b u w i) (diniDv a u v i) v) := by
  constructor
  · intro i
    fin_cases i
    · change HasDerivAt (fun w => a * cos w * sin v) (-(a * sin u * sin v)) u
      convert ((hasDerivAt_cos u).const_mul a).mul_const (sin v) using 1 <;> first | rfl | ring
    · exact ((hasDerivAt_sin u).const_mul a).mul_const (sin v)
    · change HasDerivAt (fun w => a * (cos v + log (tan (v / 2))) + b * w) b u
      convert ((hasDerivAt_id u).const_mul b).const_add
        (a * (cos v + log (tan (v / 2)))) using 1 <;> first | rfl | ring
  · intro i
    fin_cases i
    · exact (hasDerivAt_sin v).const_mul (a * cos u)
    · exact (hasDerivAt_sin v).const_mul (a * sin u)
    · change HasDerivAt (fun w => a * (cos w + log (tan (w / 2))) + b * u)
        (a * (cos v ^ 2 / sin v)) v
      have hcoef : a * (cos v ^ 2 / sin v) = a * (-sin v + 1 / sin v) := by
        field_simp [(sin_pos' hv hv').ne']
        linear_combination a * sin_sq_add_cos_sq v
      rw [hcoef]
      exact (((hasDerivAt_cos v).add (log_tan_deriv hv hv')).const_mul a).add_const
        (b * u)

private lemma det_form {a b s c : ℝ} (hs : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) :
    (a ^ 2 * s ^ 2 + b ^ 2) * (a ^ 2 * c ^ 2 / s ^ 2) -
      (a * b * c ^ 2 / s) ^ 2 = a ^ 2 * (a ^ 2 + b ^ 2) * c ^ 2 := by
  field_simp [hs]
  linear_combination -(a ^ 2 * b ^ 2 * c ^ 2) * hsc

private lemma surface_inj (a b u v U V : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hv' : v < π / 2) (hV : 0 < V) (hV' : V < π / 2)
    (h : diniSurface a b u v = diniSurface a b U V) : u = U ∧ v = V := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change a * cos u * sin v = a * cos U * sin V at h0
  change a * sin u * sin v = a * sin U * sin V at h1
  have hsq (w t : ℝ) :
      (a * cos w * sin t) ^ 2 + (a * sin w * sin t) ^ 2 = (a * sin t) ^ 2 := by
    linear_combination a ^ 2 * sin t ^ 2 * sin_sq_add_cos_sq w
  have he : (a * sin v) ^ 2 = (a * sin V) ^ 2 := by
    rw [← hsq u v, h0, h1, hsq]
  have hrad : a * sin v = a * sin V := by
    have hp : 0 < a * sin v + a * sin V :=
      add_pos (mul_pos ha (sin_pos' hv hv')) (mul_pos ha (sin_pos' hV hV'))
    have hz : (a * sin v - a * sin V) * (a * sin v + a * sin V) = 0 := by
      linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')
  have hvV := sin_inj' hv hv' hV hV' (mul_left_cancel₀ ha.ne' hrad)
  subst V
  have h2 := congrFun h 2
  change a * (cos v + log (tan (v / 2))) + b * u =
    a * (cos v + log (tan (v / 2))) + b * U at h2
  exact ⟨mul_left_cancel₀ hb.ne' (add_left_cancel h2), rfl⟩

private noncomputable def rad (a b v : ℝ) : ℝ := sqrt (a ^ 2 * sin v ^ 2 + b ^ 2)

private lemma rad_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (v : ℝ) : 0 < rad a b v :=
  sqrt_pos.2 (by positivity)

private lemma rho_affine (a b u v : ℝ) :
    diniRho a b u v = b * u + diniRho a b 0 v := by
  unfold diniRho
  ring

private lemma wedge_relation (a b u v : ℝ) :
    b * (diniToH2 a b u v).1 = a * sin v * (diniToH2 a b u v).2 := by
  unfold diniToH2
  ring

private lemma wedge_image (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hv' : v < π / 2) : inHyperbolicWedge a b (diniToH2 a b u v) := by
  have hd := rad_pos a hb v
  have he := exp_pos (diniRho a b u v)
  have hy : 0 < (diniToH2 a b u v).2 :=
    mul_pos he (div_pos hb hd)
  refine ⟨hy, mul_pos he (div_pos (mul_pos ha (sin_pos' hv hv')) hd), ?_⟩
  rw [wedge_relation]
  simpa only [mul_one] using mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (sin_lt_one' hv hv') ha) hy

private lemma wedge_preimage (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ × ℝ) (hp : inHyperbolicWedge a b p) :
    ∃! uv : ℝ × ℝ, (0 < uv.2 ∧ uv.2 < π / 2) ∧ diniToH2 a b uv.1 uv.2 = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hy, hx, hw⟩ := hp
  change 0 < y at hy
  change 0 < x at hx
  change b * x < a * y at hw
  let s := b * x / (a * y)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s < 1 := (div_lt_one (mul_pos ha hy)).2 hw
  let v := arcsin s
  have hv : 0 < v := arcsin_pos.2 hs
  have hv' : v < π / 2 := arcsin_lt_pi_div_two.2 hs'
  have hsv : sin v = s := sin_arcsin (by linarith) hs'.le
  have hxy : b * x = a * sin v * y := by
    rw [hsv]
    dsimp [s]
    field_simp [ha.ne', hy.ne']
  have hd := rad_pos a hb v
  let u := (log (y * rad a b v / b) - diniRho a b 0 v) / b
  have hr : diniRho a b u v = log (y * rad a b v / b) := by
    rw [rho_affine]
    dsimp [u]
    field_simp [hb.ne']
    ring
  have hY : (diniToH2 a b u v).2 = y := by
    change exp (diniRho a b u v) * (b / rad a b v) = y
    rw [hr, exp_log (by positivity)]
    field_simp [hb.ne', hd.ne']
  have hX : (diniToH2 a b u v).1 = x := by
    apply mul_left_cancel₀ hb.ne'
    rw [wedge_relation, hY, ← hxy]
  refine ⟨(u, v), ⟨⟨hv, hv'⟩, Prod.ext hX hY⟩, ?_⟩
  rintro ⟨U, V⟩ ⟨⟨hV, hV'⟩, he⟩
  change diniToH2 a b U V = (x, y) at he
  have hrel := wedge_relation a b U V
  rw [he] at hrel
  change b * x = a * sin V * y at hrel
  have hsEq : sin V = sin v := by
    apply mul_left_cancel₀ (mul_pos ha hy).ne'
    linear_combination hxy - hrel
  have hVe : V = v := sin_inj' hV hV' hv hv' hsEq
  subst V
  have hYE := congrArg Prod.snd he
  rw [← hY] at hYE
  change exp (diniRho a b U v) * (b / rad a b v) =
    exp (diniRho a b u v) * (b / rad a b v) at hYE
  have heR := exp_injective (mul_right_cancel₀ (div_pos hb hd).ne' hYE)
  rw [rho_affine a b U v, rho_affine a b u v] at heR
  exact Prod.ext (mul_left_cancel₀ hb.ne' (add_right_cancel heR)) rfl

private lemma rho_v {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv : 0 < v) (hv' : v < π / 2) :
    HasDerivAt (fun w => diniRho a b u w)
      (a * b ^ 2 * cos v ^ 2 / (sin v * (a ^ 2 * sin v ^ 2 + b ^ 2))) v := by
  let d := a ^ 2 * sin v ^ 2 + b ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hs := (sin_pos' hv hv').ne'
  have ha1 : a < 1 := by nlinarith [sq_nonneg (a - 1), mul_pos hb hb]
  have hc := cos_pos' hv hv'
  have hn : 0 < 1 - a * cos v := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one v) ha.le
    linarith
  have hp : 0 < 1 + a * cos v := by positivity
  have hprod : (1 - a * cos v) * (1 + a * cos v) = d := by
    dsimp [d]
    linear_combination -hab - a ^ 2 * sin_sq_add_cos_sq v
  have hn' : HasDerivAt (fun w => 1 - a * cos w) (a * sin v) v := by
    convert ((hasDerivAt_cos v).const_mul a).const_sub 1 using 1 <;> first | rfl | ring
  have hp' : HasDerivAt (fun w => 1 + a * cos w) (a * -sin v) v :=
    ((hasDerivAt_cos v).const_mul a).const_add 1
  have hcoef :
      ((a * sin v * (1 + a * cos v) - (1 - a * cos v) * (a * -sin v)) /
        (1 + a * cos v) ^ 2) / ((1 - a * cos v) / (1 + a * cos v)) =
          2 * a * sin v / d := by
    rw [← hprod]
    field_simp [hn.ne', hp.ne'] <;> ring
  have hq : HasDerivAt (fun w => log ((1 - a * cos w) / (1 + a * cos w)))
      (2 * a * sin v / d) v := by
    rw [← hcoef]
    exact (hn'.div hp' hp.ne').log (div_pos hn hp).ne'
  have hdsub : d - sin v ^ 2 = b ^ 2 * cos v ^ 2 := by
    dsimp [d]
    linear_combination sin v ^ 2 * hab - b ^ 2 * sin_sq_add_cos_sq v
  have hm : a * (1 / sin v) - (1 / 2) * (2 * a * sin v / d) =
      a * b ^ 2 * cos v ^ 2 / (sin v * d) := by
    calc
      _ = a * (d - sin v ^ 2) / (sin v * d) := by
        field_simp [hs, hd.ne'] <;> ring
      _ = _ := by rw [hdsub]; ring
  change HasDerivAt (fun w => diniRho a b u w)
    (a * b ^ 2 * cos v ^ 2 / (sin v * d)) v
  rw [← hm]
  exact (((log_tan_deriv hv hv').const_mul a).const_add (b * u)).sub
    (hq.const_mul (1 / 2))

private lemma rad_deriv (a : ℝ) {b : ℝ} (hb : 0 < b) (v : ℝ) :
    HasDerivAt (rad a b) (a ^ 2 * sin v * cos v / rad a b v) v := by
  have hinner : HasDerivAt (fun w => a ^ 2 * sin w ^ 2 + b ^ 2)
      (2 * a ^ 2 * sin v * cos v) v := by
    have hsin := hasDerivAt_sin v
    have hc : 2 * a ^ 2 * sin v * cos v = a ^ 2 * (cos v * sin v + sin v * cos v) := by ring
    rw [hc]
    rw [show (fun w => a ^ 2 * sin w ^ 2 + b ^ 2) =
      (fun w => a ^ 2 * (sin w * sin w) + b ^ 2) by
        funext w
        rw [pow_two (sin w)]]
    exact ((hsin.mul hsin).const_mul (a ^ 2)).add_const (b ^ 2)
  have hp : 0 < a ^ 2 * sin v ^ 2 + b ^ 2 := by positivity
  have ht := (hasDerivAt_sqrt hp.ne').comp v hinner
  have hc : a ^ 2 * sin v * cos v / rad a b v =
      (1 / (2 * rad a b v)) * (2 * a ^ 2 * sin v * cos v) := by
    field_simp [(rad_pos a hb v).ne'] <;> ring
  rw [hc]
  exact ht

private lemma to_coords (a b u v : ℝ) :
    diniToH2 a b u v =
      (exp (diniRho a b u v) / rad a b v * (a * sin v),
        exp (diniRho a b u v) / rad a b v * b) := by
  apply Prod.ext <;> simp only [diniToH2, rad] <;> ring

private lemma metric_square (A P b L dv : ℝ) (hb : b ≠ 0) :
    let d := A ^ 2 + b ^ 2
    ((A * (L - (A * P / d) * dv) + P * dv) ^ 2 +
      (b * (L - (A * P / d) * dv)) ^ 2) / b ^ 2 =
        d / b ^ 2 * L ^ 2 + P ^ 2 / d * dv ^ 2 := by
  dsimp
  have hd : 0 < A ^ 2 + b ^ 2 := by positivity
  field_simp [hb, hd.ne']
  ring

private lemma metric (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (u v : ℝ) (hv : 0 < v) (hv' : v < π / 2) :
    ∃ (xu xv yu yv : ℝ),
      HasDerivAt (fun w => (diniToH2 a b w v).1) xu u ∧
      HasDerivAt (fun w => (diniToH2 a b u w).1) xv v ∧
      HasDerivAt (fun w => (diniToH2 a b w v).2) yu u ∧
      HasDerivAt (fun w => (diniToH2 a b u w).2) yv v ∧
      ∀ du dv : ℝ,
        ((xu * du + xv * dv) ^ 2 + (yu * du + yv * dv) ^ 2) /
            (diniToH2 a b u v).2 ^ 2 =
          vecDot3 (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
            (fun i => du * diniDu a b u v i + dv * diniDv a u v i) := by
  simp only [to_coords]
  let A := a * sin v
  let P := a * cos v
  let d := A ^ 2 + b ^ 2
  let m := a * b ^ 2 * cos v ^ 2 / (sin v * d)
  let q := m - A * P / d
  let f := exp (diniRho a b u v) / rad a b v
  have hdp : 0 < d := by dsimp [d]; positivity
  have hd : d = a ^ 2 * sin v ^ 2 + b ^ 2 := by dsimp [d, A]; ring
  have hrad := rad_pos a hb v
  have hrad2 : rad a b v ^ 2 = d := by
    rw [hd]
    exact sq_sqrt (by positivity)
  have hf : 0 < f := div_pos (exp_pos _) hrad
  have hru : HasDerivAt (fun w => diniRho a b w v) b u := by
    rw [show (fun w => diniRho a b w v) = (fun w => b * w + diniRho a b 0 v) from
      funext (fun w => rho_affine a b w v)]
    convert ((hasDerivAt_id u).const_mul b).add_const (diniRho a b 0 v) using 1 <;>
      first | rfl | ring
  have hrv : HasDerivAt (fun w => diniRho a b u w) m v := by
    dsimp [m]
    rw [hd]
    exact rho_v ha hb hab hv hv'
  have hfu : HasDerivAt (fun w => exp (diniRho a b w v) / rad a b v) (f * b) u := by
    have h := ((hasDerivAt_exp (diniRho a b u v)).comp u hru).div_const (rad a b v)
    convert h using 1 <;> first | rfl | (dsimp [f, Function.comp_def]; ring)
  have hfv : HasDerivAt (fun w => exp (diniRho a b u w) / rad a b w) (f * q) v := by
    have h := ((hasDerivAt_exp (diniRho a b u v)).comp v hrv).div (rad_deriv a hb v)
      hrad.ne'
    have hcoef : f * q =
        (exp (diniRho a b u v) * m * rad a b v -
          exp (diniRho a b u v) * (a ^ 2 * sin v * cos v / rad a b v)) /
            rad a b v ^ 2 := by
      dsimp [f, q]
      rw [← hrad2]
      dsimp [A, P]
      field_simp [hrad.ne'] <;> ring
    rw [hcoef]
    exact h
  have hA : HasDerivAt (fun w => a * sin w) P v := (hasDerivAt_sin v).const_mul a
  refine ⟨f * b * A, f * q * A + f * P, f * b * b, f * q * b,
    hfu.mul_const A, hfv.mul hA, hfu.mul_const b, hfv.mul_const b, ?_⟩
  intro du dv
  change ((f * b * A * du + (f * q * A + f * P) * dv) ^ 2 +
      (f * b * b * du + f * q * b * dv) ^ 2) / (f * b) ^ 2 = _
  have hleft :
      ((f * b * A * du + (f * q * A + f * P) * dv) ^ 2 +
        (f * b * b * du + f * q * b * dv) ^ 2) / (f * b) ^ 2 =
        d / b ^ 2 * (b * du + m * dv) ^ 2 + P ^ 2 / d * dv ^ 2 := by
    calc
      _ = ((A * ((b * du + m * dv) - (A * P / d) * dv) + P * dv) ^ 2 +
          (b * ((b * du + m * dv) - (A * P / d) * dv)) ^ 2) / b ^ 2 := by
        dsimp [q]
        field_simp [hf.ne', hb.ne'] <;> ring
      _ = _ := metric_square A P b _ dv hb.ne'
  rw [hleft]
  have hs := (sin_pos' hv hv').ne'
  have hds : d = sin v ^ 2 + b ^ 2 * cos v ^ 2 := by
    rw [hd]
    linear_combination sin v ^ 2 * hab - b ^ 2 * sin_sq_add_cos_sq v
  have hE : d / b ^ 2 * b ^ 2 = d := by field_simp [hb.ne']
  have hF : d / b ^ 2 * (b * m) = a * b * cos v ^ 2 / sin v := by
    dsimp [m]
    field_simp [hb.ne', hs, hdp.ne']
  have hG : d / b ^ 2 * m ^ 2 + P ^ 2 / d = a ^ 2 * cos v ^ 2 / sin v ^ 2 := by
    calc
      _ = a ^ 2 * cos v ^ 2 / (sin v ^ 2 * d) *
          (sin v ^ 2 + b ^ 2 * cos v ^ 2) := by
        dsimp [m, P]
        field_simp [hb.ne', hs, hdp.ne'] <;> ring
      _ = _ := by rw [← hds]; field_simp [hs, hdp.ne']
  obtain ⟨hEE, hFF, hGG⟩ := form (a := a) (b := b) (u := u) hs
  have hexpand :
      vecDot3 (fun i => du * diniDu a b u v i + dv * diniDv a u v i)
          (fun i => du * diniDu a b u v i + dv * diniDv a u v i) =
        du ^ 2 * vecDot3 (diniDu a b u v) (diniDu a b u v) +
          2 * du * dv * vecDot3 (diniDu a b u v) (diniDv a u v) +
          dv ^ 2 * vecDot3 (diniDv a u v) (diniDv a u v) := by
    unfold vecDot3
    ring
  calc
    _ = (d / b ^ 2 * b ^ 2) * du ^ 2 + 2 * du * dv * (d / b ^ 2 * (b * m)) +
        dv ^ 2 * (d / b ^ 2 * m ^ 2 + P ^ 2 / d) := by ring
    _ = _ := by
      rw [hE, hF, hG, hd, hexpand, hEE, hFF, hGG]
      ring

private lemma large_disks (R : ℝ) :
    ∃ (a b : ℝ) (p₀ : ℝ × ℝ),
      0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ inHyperbolicWedge a b p₀ ∧
        ∀ p : ℝ × ℝ, inHyperbolicDisk p₀ p R → inHyperbolicWedge a b p := by
  let C := cosh R
  have hC : 1 ≤ C := one_le_cosh R
  have hCp : 0 < C := by linarith
  let k := 6 * C ^ 2
  let d := sqrt (k ^ 2 + 1)
  have hd : 0 < d := sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = k ^ 2 + 1 := sq_sqrt (by positivity)
  let a := k / d
  let b := 1 / d
  have ha : 0 < a := by dsimp [a, k]; positivity
  have hb : 0 < b := div_pos one_pos hd
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [hd.ne']
    linarith [hd2]
  have hak : b * k = a := by dsimp [a, b]; ring
  refine ⟨a, b, (2 * C, 1), ha, hb, hab, ⟨one_pos, by positivity, ?_⟩, ?_⟩
  · change b * (2 * C) < a * 1
    rw [← hak, mul_one]
    apply mul_lt_mul_of_pos_left _ hb
    dsimp [k]
    nlinarith [mul_nonneg hCp.le (sub_nonneg.mpr hC)]
  · rintro ⟨x, y⟩ ⟨hy, h⟩
    change 0 < y at hy
    change 1 + ((x - 2 * C) ^ 2 + (y - 1) ^ 2) / (2 * y * 1) < C at h
    have hh := (div_lt_iff₀ (show 0 < 2 * y * 1 by positivity)).mp
      (show ((x - 2 * C) ^ 2 + (y - 1) ^ 2) / (2 * y * 1) < C - 1 by linarith)
    have hball : (x - 2 * C) ^ 2 + y ^ 2 + 1 < 2 * y * C := by nlinarith only [hh]
    have hbound : (x - 2 * C) ^ 2 < C ^ 2 := by
      nlinarith only [hball, sq_nonneg (y - C)]
    have hx : 0 < x := by
      by_contra! hxn
      nlinarith only [hbound, sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos hCp.le hxn,
        sq_nonneg C]
    have hx' : x < 3 * C := by
      by_contra! hxn
      have hh' : 0 ≤ (x - 3 * C) * (x - C) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hbound, hh']
    have hy' : 1 < 2 * y * C := by
      nlinarith only [hball, sq_nonneg (x - 2 * C), sq_nonneg y]
    refine ⟨hy, hx, ?_⟩
    change b * x < a * y
    rw [← hak, mul_assoc]
    apply mul_lt_mul_of_pos_left _ hb
    have hky : 3 * C < k * y := by
      dsimp [k]
      nlinarith only [mul_lt_mul_of_pos_left hy' (show 0 < 3 * C by positivity)]
    exact hx'.trans hky

end OMA.S_mo_397310.Helper

open OMA.S_mo_397310 OMA.S_mo_397310.Helper

theorem OMA.solution : type_of% @OMA.S_mo_397310.main := by
  refine ⟨?_, surface_inj, ?_, fun R _ => large_disks R⟩
  · intro a b u v ha hb hv hv'
    obtain ⟨hu, hvd⟩ := surface_derivs a b u v hv hv'
    obtain ⟨hE, hF, hG⟩ := form (a := a) (b := b) (u := u) (sin_pos' hv hv').ne'
    have hdet :
        vecDot3 (diniDu a b u v) (diniDu a b u v) *
          vecDot3 (diniDv a u v) (diniDv a u v) -
          vecDot3 (diniDu a b u v) (diniDv a u v) ^ 2 =
          a ^ 2 * (a ^ 2 + b ^ 2) * Real.cos v ^ 2 := by
      rw [hE, hF, hG]
      exact det_form (sin_pos' hv hv').ne' (Real.sin_sq_add_cos_sq v)
    refine ⟨hu, hvd, hE, hF, hG, hdet, ?_⟩
    rw [hdet]
    have hc := cos_pos' hv hv'
    positivity
  · intro a b ha hb hab
    exact ⟨fun u v => wedge_image a b u v ha hb, wedge_preimage a b ha hb,
      metric a b ha hb hab⟩
