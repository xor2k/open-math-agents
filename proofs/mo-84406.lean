import OMAStatements.S_mo_84406
open OMA.S_mo_84406
open Set MeasureTheory Filter
namespace Mo84406

noncomputable abbrev b : ℝ := Real.pi / 2

noncomputable def w (x : ℝ) : ℝ :=
  Real.log (Real.sin x / (1 - Real.cos x)) + b

lemma bpos : 0 < b := by unfold b; positivity

lemma blt : b < 2 := by unfold b; linarith [Real.pi_lt_four]

lemma trig {x : ℝ} (hx : x ∈ Ioc 0 b) :
    0 < Real.sin x ∧ 0 < 1 - Real.cos x ∧ 0 ≤ Real.cos x := by
  have hp : x < Real.pi := by
    have := hx.2
    unfold b at this
    linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hp
  have hc := Real.cos_le_one x
  have hsc := Real.sin_sq_add_cos_sq x
  have hne : Real.cos x ≠ 1 := by
    intro he
    rw [he] at hsc
    nlinarith
  exact ⟨hs, sub_pos.mpr (lt_of_le_of_ne hc hne),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, bpos], hx.2⟩⟩

lemma w_eq {x : ℝ} (hx : x ∈ Ioc 0 b) :
    w x = Real.log (1 + Real.cos x) - Real.log (Real.sin x) + b := by
  obtain ⟨hs, hc, hc'⟩ := trig hx
  have he : Real.sin x / (1 - Real.cos x) = (1 + Real.cos x) / Real.sin x := by
    apply (div_eq_div_iff hc.ne' hs.ne').2
    nlinarith [Real.sin_sq_add_cos_sq x]
  rw [w, he, Real.log_div (by positivity) hs.ne']

lemma w_bounds {x : ℝ} (hx : x ∈ Ioc 0 b) :
    0 ≤ w x ∧ w x * Real.sin x ≤ 4 := by
  obtain ⟨hs, hc, hc'⟩ := trig hx
  have hsin := Real.sin_le_one x
  have hcos := Real.cos_le_one x
  rw [w_eq hx]
  constructor
  · have h₁ := Real.log_nonneg (show 1 ≤ 1 + Real.cos x by linarith)
    have h₂ := Real.log_nonpos hs.le hsin
    linarith [bpos]
  · have ht : 0 < (1 + Real.cos x) / Real.sin x := by positivity
    have hh := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (by positivity) hs.ne'] at hh
    have hm := mul_le_mul_of_nonneg_right hh hs.le
    have hd : ((1 + Real.cos x) / Real.sin x) * Real.sin x = 1 + Real.cos x := by
      field_simp
    simp only [sub_mul, hd, one_mul] at hm
    have hb : b * Real.sin x ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsin bpos.le, blt]
    rw [add_mul]
    linarith

lemma w_deriv {x : ℝ} (hx : x ∈ Ioc 0 b) :
    HasDerivAt w (-1 / Real.sin x) x := by
  obtain ⟨hs, hc, hc'⟩ := trig hx
  have hd := (((Real.hasDerivAt_sin x).div
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)) hc.ne').log
    (div_ne_zero hs.ne' hc.ne')).add_const b
  refine hd.congr_deriv ?_
  change ((Real.cos x * (1 - Real.cos x) - Real.sin x * (0 - -Real.sin x)) / (1 - Real.cos x)^2) / (Real.sin x / (1 - Real.cos x)) = _
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma w_int : IntervalIntegrable w volume 0 b := by
  have h : ContinuousOn (fun x : ℝ => Real.log (1 + Real.cos x)) (uIcc 0 b) := by
    rw [uIcc_of_le bpos.le]
    apply (continuous_const.add Real.continuous_cos).continuousOn.log
    intro x hx
    have hh := Real.cos_nonneg_of_mem_Icc (show x ∈ Icc (-b) b from
      ⟨by linarith [hx.1, bpos], hx.2⟩)
    change (1 + Real.cos x) ≠ 0
    linarith
  apply ((h.intervalIntegrable.sub intervalIntegrable_log_sin).add
    (intervalIntegrable_const (c := b))).congr_ae
  rw [uIoc_of_le bpos.le]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := b))] with x hx
  exact (w_eq hx).symm

lemma w_upper {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    w x ≤ 8 / a := by
  have hxb : x ∈ Ioc 0 b := ⟨ha.trans_le hx.1, hx.2⟩
  have hw := w_bounds hxb
  have hs := Real.mul_le_sin hxb.1.le hxb.2
  have h : a / 2 ≤ Real.sin x := by
    have hc : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      apply (le_div_iff₀ Real.pi_pos).2
      linarith [Real.pi_lt_four]
    calc
      a / 2 = (1 / 2) * a := by ring
      _ ≤ (2 / Real.pi) * x := mul_le_mul hc hx.1 ha.le (by positivity)
      _ ≤ _ := hs
  apply (le_div_iff₀ ha).2
  nlinarith [mul_le_mul_of_nonneg_left h hw.1, hw.2]

noncomputable def N (a d : ℝ) := Real.sqrt (a^2+d^2)

lemma N_norm (a d : ℝ) :
    ‖WithLp.toLp 2 (a,d)‖ = N a d := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [N, Real.norm_eq_abs, sq_abs]

lemma N_support (a d r A : ℝ) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hu : A^2 * (1+r^2) = 1) : A * (r*a-d) ≤ N a d := by
  have hn := Real.sq_sqrt (show 0 ≤ a^2+d^2 by positivity)
  have he : (A * (r*a-d))^2 + (A*(a+r*d))^2 = a^2+d^2 := by
    linear_combination (a^2+d^2) * hu
  by_contra! h
  have hp : 0 ≤ N a d := Real.sqrt_nonneg _
  have := mul_pos (sub_pos.mpr h) (show 0 < A*(r*a-d)+N a d by linarith)
  dsimp [N] at *
  nlinarith [sq_nonneg (A*(a+r*d))]

lemma N_mix (a d z v θ e : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    N ((1-θ)*a+θ*z+e) ((1-θ)*d+θ*v) ≤ (1-θ)*N a d+θ*N z v+|e| := by
  let X := WithLp.toLp 2 (a,d)
  let Y := WithLp.toLp 2 (z,v)
  let E := WithLp.toLp 2 (e,(0:ℝ))
  have he : ‖E‖ = |e| := by
    rw [N_norm]
    simp [N, Real.sqrt_sq_eq_abs]
  have hm : (1-θ) • X + θ • Y + E =
      WithLp.toLp 2 ((1-θ)*a+θ*z+e, (1-θ)*d+θ*v) := by
    simp only [X,Y,E, ← WithLp.toLp_add, ← WithLp.toLp_smul]
    congr 1
    simp [Prod.smul_def, smul_eq_mul]
  have hh := (norm_add_le ((1-θ) • X + θ • Y) E).trans
    (add_le_add_left (norm_add_le ((1-θ) • X) (θ • Y)) _)
  rw [hm, N_norm, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg h₀, he] at hh
  simpa only [X,Y,N_norm] using hh
noncomputable def H (t : ℝ) := (max t 0)^2

lemma H_deriv (t : ℝ) : HasDerivAt H (2*max t 0) t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [max_eq_right ht.le, mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with x hx
    simp [H, max_eq_right (le_of_lt (show x < 0 from hx))]
  · subst t
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have he : slope H 0 = fun x => max x 0 := by
      funext x
      simp only [slope_def_field, H, max_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      by_cases hx : 0 < x
      · rw [max_eq_left hx.le]
        field_simp
      · simp [max_eq_right (le_of_not_gt hx)]
    rw [he]
    have h : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    have hh := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({(0:ℝ)}ᶜ)))
    simpa only [max_self] using hh
  · rw [max_eq_left ht.le]
    apply ((hasDerivAt_id t).pow 2 |>.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [H, max_eq_left (le_of_lt (show 0 < x from hx))]

noncomputable def φ (η t : ℝ) := (H t - H (t-η))/(2*η)
noncomputable def θ (η t : ℝ) := (max t 0 - max (t-η) 0)/η

lemma φ_deriv (η t : ℝ) :
    HasDerivAt (φ η) (θ η t) t := by
  have hh := ((H_deriv t).sub ((H_deriv (t-η)).comp t
    ((hasDerivAt_id t).sub_const η))).div_const (2*η)
  refine hh.congr_deriv ?_
  change (2 * max t 0 - 2 * max (t-η) 0 * 1) / (2 * η) = θ η t
  simp only [θ, sub_zero, mul_one]
  rw [← mul_sub]
  by_cases he : η = 0
  · simp [he]
  · field_simp

lemma φ_cd (η : ℝ) : ContDiff ℝ 1 (φ η) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (φ_deriv η x).differentiableAt, ?_⟩
  have he : deriv (φ η) = θ η := funext fun x => (φ_deriv η x).deriv
  rw [he]
  unfold θ
  fun_prop

lemma φ_bounds {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ θ η t ∧ θ η t ≤ 1 ∧ 0 ≤ φ η t ∧ φ η t ≤ max t 0 ∧
    t-η ≤ φ η t ∧ |φ η t - θ η t*t| ≤ η := by
  have he : η ≠ 0 := hη.ne'
  by_cases ht : t ≤ 0
  · have hh : t-η ≤ 0 := by linarith
    simp [φ, θ, H, max_eq_right ht, max_eq_right hh, hη.le, hh]
  have ht' : 0 ≤ t := (lt_of_not_ge ht).le
  by_cases h : t-η ≤ 0
  · simp [θ, φ, H, max_eq_left ht', max_eq_right h]
    have hu : t ≤ η := by linarith
    have hm := mul_le_mul_of_nonneg_right hu ht'
    have hm' := mul_le_mul_of_nonneg_left hu hη.le
    have hp : 0 ≤ t^2/(2*η) := by positivity
    have heq : t^2/(2*η) - t/η*t = -(t^2/(2*η)) := by field_simp; ring
    refine ⟨by positivity, (div_le_iff₀ hη).2 (by linarith), hp,
      (div_le_iff₀ (show 0 < 2*η by positivity)).2 (by nlinarith), by linarith, ?_⟩
    rw [heq, abs_neg, abs_of_nonneg hp]
    exact (div_le_iff₀ (show 0 < 2*η by positivity)).2 (by nlinarith [sq_nonneg η])
  · have h' : 0 ≤ t-η := (lt_of_not_ge h).le
    have hθ : θ η t = 1 := by
      simp only [θ, max_eq_left ht', max_eq_left h']
      field_simp
      ring
    have hφ : φ η t = t-η/2 := by
      simp only [φ,H,max_eq_left ht',max_eq_left h']
      field_simp
      ring
    rw [hθ,hφ, max_eq_left ht']
    refine ⟨by norm_num, le_rfl, by linarith, by linarith, by linarith, ?_⟩
    rw [abs_le]
    constructor <;> linarith

lemma φ_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ 0) : φ η t = 0 := by
  simp [φ, H, max_eq_right ht, max_eq_right (show t-η ≤ 0 by linarith)]

noncomputable def L (x a d : ℝ) := w x * N a d + b*d + 1

lemma L_compare (x a d z v r A η : ℝ) (hw : 0 ≤ w x)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hA1 : A*r ≤ 1)
    (hu : A^2*(1+r^2)=1) (hz : z = -r*v) (hv : v ≤ 0) (hη : 0 < η) :
    L x (a+φ η (z-a)) (d+θ η (z-a)*(v-d)) - L x a d ≤
      w x*A*r*φ η (z-a) + (b-w x*A)*(θ η (z-a)*(v-d)) + 2*w x*η := by
  obtain ⟨ht₀,ht₁,_,_,_,he⟩ := φ_bounds hη (z-a)
  let t := θ η (z-a)
  let e := φ η (z-a) - t*(z-a)
  have heq : N z v = A*(r*z-v) := by
    have hh : 0 ≤ A*(r*z-v) := by rw [hz]; exact mul_nonneg hA (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hv])
    have hn := Real.sq_sqrt (show 0 ≤ z^2+v^2 by positivity)
    have hsq : (A*(r*z-v))^2 = z^2+v^2 := by
      rw [hz]
      linear_combination (v^2*(1+r^2))*hu
    have hN : 0 ≤ N z v := Real.sqrt_nonneg _
    have hN2 : (N z v)^2 = z^2+v^2 := hn
    nlinarith [mul_nonneg hh hN]
  have hm := N_mix a d z v t e ht₀ ht₁
  have harg : (1-t)*a+t*z+e = a+φ η (z-a) := by dsimp [e]; ring
  have harg' : (1-t)*d+t*v = d+t*(v-d) := by ring
  rw [harg,harg',heq] at hm
  have hsup := N_support a d r A hr hA hu
  have hstep : N (a+φ η (z-a)) (d+t*(v-d)) - N a d ≤
      A*r*(t*(z-a))-A*(t*(v-d))+|e| := by
    have hh := mul_le_mul_of_nonneg_left hsup ht₀
    change 0 ≤ t at ht₀
    nlinarith only [hm, hh]
  have hq : A*r*(-e) ≤ η := by
    calc
      A*r*(-e) ≤ A*r*|e| := mul_le_mul_of_nonneg_left (neg_le_abs e) (mul_nonneg hA hr)
      _ ≤ |e| := by simpa using mul_le_mul_of_nonneg_right hA1 (abs_nonneg e)
      _ ≤ η := he
  have hh : N (a+φ η (z-a)) (d+t*(v-d)) - N a d ≤
      A*r*φ η (z-a)-A*(t*(v-d))+2*η := by
    change |e| ≤ η at he
    dsimp [e] at hq
    linarith only [hstep, hq, he]
  have hh' := mul_le_mul_of_nonneg_left hh hw
  change L x (a+φ η (z-a)) (d+t*(v-d)) - L x a d ≤ _
  unfold L
  linarith only [hh']
noncomputable def z (ε x : ℝ) :=
  Real.exp (40*(Real.sqrt (b+ε-x)-Real.sqrt (b+1)))/2
noncomputable def c : ℝ := Real.exp (-40*Real.sqrt (b+1))/2
noncomputable def r (ε x : ℝ) := Real.sqrt (b+ε-x)/20
noncomputable def A (ε x : ℝ) := (Real.sqrt (1+(b+ε-x)/400))⁻¹
noncomputable def D (ε x : ℝ) := A ε x / (800*(1+(b+ε-x)/400))
noncomputable def p (ε x : ℝ) := b-w x*A ε x
noncomputable def q (ε x : ℝ) := w x*A ε x*r ε x
noncomputable def P (ε x : ℝ) := A ε x / Real.sin x - w x*D ε x

lemma cpos : 0 < c := by unfold c; positivity

lemma z_bounds {ε x : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hx : x ∈ Icc 0 b) :
    c ≤ z ε x ∧ z ε x ≤ 1/2 := by
  have hh : √(b+ε-x) ≤ √(b+1) := Real.sqrt_le_sqrt (by linarith [hx.1])
  have hs := Real.sqrt_nonneg (b+ε-x)
  have h₁ := Real.exp_le_exp.mpr (show -40*√(b+1) ≤ 40*(√(b+ε-x)-√(b+1)) by linarith)
  have h₂ := Real.exp_le_exp.mpr (show 40*(√(b+ε-x)-√(b+1)) ≤ 0 by linarith)
  rw [Real.exp_zero] at h₂
  unfold c z
  constructor <;> linarith

lemma z_cd {ε : ℝ} (he : 0 < ε) : ContDiffOn ℝ 1 (z ε) (Icc 0 b) := by
  have h : ContDiffOn ℝ 1 (fun x => √(b+ε-x)) (Icc 0 b) := by
    apply ContDiffOn.sqrt (by fun_prop)
    intro x hx
    linarith [hx.2]
  unfold z
  fun_prop

lemma z_deriv {ε x : ℝ} (he : 0 < ε) (hx : x ≤ b) :
    HasDerivAt (z ε) (-(z ε x)/(r ε x)) x := by
  have hs : 0 < b+ε-x := by linarith
  have hroot := Real.sqrt_pos.2 hs
  have h := (Real.hasDerivAt_sqrt hs.ne').comp x ((hasDerivAt_const x (b+ε)).sub (hasDerivAt_id x))
  have hd := ((h.sub_const (√(b+1))).const_mul 40).exp.div_const 2
  refine hd.congr_deriv ?_
  simp only [z,r,Function.comp_apply,id_eq,zero_sub]
  field_simp
  ring

lemma A_deriv {ε x : ℝ} (he : 0 < ε) (hx : x ≤ b) :
    HasDerivAt (A ε) (D ε x) x := by
  have hs : 0 < 1+(b+ε-x)/400 := by linarith
  have hh := Real.sqrt_pos.2 hs
  have h := (Real.hasDerivAt_sqrt hs.ne').comp x
    ((((hasDerivAt_const x (b+ε)).sub (hasDerivAt_id x)).div_const 400).const_add 1)
  refine (h.inv hh.ne').congr_deriv ?_
  let s := 1+(b+ε-x)/400
  change -(1 / (2 * √s) * ((0-1)/400)) / (√s)^2 = (√s)⁻¹ / (800*s)
  have hsq : (√s)^2 = s := Real.sq_sqrt hs.le
  rw [hsq]
  generalize hs' : s = v at *
  have hv : 0 < v := hs' ▸ (show 0 < s from hs)
  have hh' : 0 < √v := Real.sqrt_pos.2 hv
  field_simp <;> norm_num

lemma p_deriv {ε x : ℝ} (he : 0 < ε) (hx : x ∈ Ioc 0 b) :
    HasDerivAt (p ε) (P ε x) x := by
  refine ((hasDerivAt_const x b).sub ((w_deriv hx).mul (A_deriv he hx.2))).congr_deriv ?_
  unfold P
  ring

lemma Ar_bounds {ε x : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hx : x ∈ Icc 0 b) :
    0 < r ε x ∧ r ε x ≤ 1/10 ∧ 1/2 ≤ A ε x ∧ A ε x ≤ 1 ∧
    (A ε x)^2*(1+(r ε x)^2)=1 := by
  have hs : 0 < b+ε-x := by linarith [hx.2]
  have hs' : b+ε-x ≤ 4 := by linarith [hx.1, blt]
  have hu : 0 < 1+(b+ε-x)/400 := by linarith
  have hh := Real.sqrt_pos.2 hu
  have hh' := Real.sq_sqrt hu.le
  have hr := Real.sq_sqrt hs.le
  have hr₀ := Real.sqrt_pos.2 hs
  unfold r A
  refine ⟨by positivity, by nlinarith, ?_, ?_, ?_⟩
  · rw [inv_eq_one_div, le_div_iff₀ hh]
    nlinarith
  · rw [inv_eq_one_div, div_le_iff₀ hh]
    nlinarith
  · rw [inv_pow, hh', div_pow, hr]
    rw [show 1 + (b+ε-x)/400 = 1 + (b+ε-x)/20^2 by ring]
    norm_num only [show (20:ℝ)^2 = 400 by norm_num]
    exact inv_mul_cancel₀ hu.ne'

lemma residual {ε x : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hx : x ∈ Ioc 0 b) :
    q ε x - P ε x ≤ -(1/4) := by
  obtain ⟨hr,hr',hA,hA',_⟩ := Ar_bounds he he' ⟨hx.1.le,hx.2⟩
  obtain ⟨hw,hw'⟩ := w_bounds hx
  obtain ⟨hs,_,_⟩ := trig hx
  have hu : 1 ≤ 1+(b+ε-x)/400 := by linarith [hx.2]
  have hD : D ε x ≤ A ε x / 800 := by
    unfold D
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hwr := mul_le_mul_of_nonneg_left hr' (show 0 ≤ w x*A ε x by positivity)
  have hwD := mul_le_mul_of_nonneg_left hD hw
  have hwB : w x ≤ 4 / Real.sin x := (le_div_iff₀ hs).2 hw'
  have ht := mul_le_mul_of_nonneg_right hwB (show 0 ≤ A ε x by linarith)
  have hAs : A ε x ≤ A ε x / Real.sin x := by
    apply (le_div_iff₀ hs).2
    simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one x) (show 0 ≤ A ε x by linarith)
  unfold q P
  rw [div_mul_eq_mul_div] at ht
  ring_nf at hwr hwD ht hAs ⊢
  linarith

lemma p_end {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) : p ε b ≤ ε := by
  have hw : w b = b := by simp [w,b]
  have hh : 0 < √(1+ε/400) := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1+ε/400 by positivity)
  have ht : 1 ≤ √(1+ε/400) := by nlinarith
  have hdiff : √(1+ε/400)-1 ≤ ε/400 := by nlinarith
  have h : 1-(√(1+ε/400))⁻¹ ≤ ε/400 := by
    calc
      1-(√(1+ε/400))⁻¹ = (√(1+ε/400)-1)/√(1+ε/400) := by
        field_simp
      _ ≤ ε/400 := (div_le_iff₀ hh).2 (by
        nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ ε/400 by positivity)])
  have hb := mul_le_mul_of_nonneg_left h bpos.le
  have hc := mul_le_mul_of_nonneg_right blt.le (show 0 ≤ ε/400 by positivity)
  unfold p A
  rw [hw]
  rw [add_sub_cancel_left]
  nlinarith

lemma ae_interior {a : ℝ} (ha : a ≤ b) :
    ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → x ∈ Ioo a b := by
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ b := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := volume) b)
  rw [uIoc_of_le ha]
  filter_upwards [h] with x hx h'
  exact ⟨h'.1, lt_of_le_of_ne h'.2 hx⟩

lemma y_deriv {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 b))
    {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivAt y (derivWithin y (Icc 0 b) x) x :=
  ((hy.differentiableOn (by norm_num)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)

lemma func_repr {y : ℝ → ℝ} :
    functional y = ∫ x in (0:ℝ)..b, L x (y x) (derivWithin y (Icc 0 b) x) := by
  unfold functional
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_interior bpos.le] with x hx h
  have hx' := hx h
  rw [if_neg hx'.1.ne', derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hx'.1 hx'.2) Ioo_subset_Icc_self)]
  unfold L w N
  ring

lemma L_int {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc 0 b)) :
    IntervalIntegrable (fun x => L x (y x) (derivWithin y (Icc 0 b) x)) volume 0 b := by
  have hd := hy.continuousOn_derivWithin (uniqueDiffOn_Icc bpos) (by norm_num)
  have hn : ContinuousOn (fun x => N (y x) (derivWithin y (Icc 0 b) x)) (uIcc 0 b) := by
    rw [uIcc_of_le bpos.le]
    have hy' := hy.continuousOn
    unfold N
    fun_prop
  have hm : ContinuousOn (fun x => b*derivWithin y (Icc 0 b) x) (uIcc 0 b) := by
    rw [uIcc_of_le bpos.le]
    exact continuousOn_const.mul hd
  exact ((w_int.mul_continuousOn hn).add hm.intervalIntegrable).add intervalIntegrable_const
end Mo84406

open Mo84406

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_mo_84406.main := by
  classical
  change ¬ ∃ y ∈ admissible, y b = 0 ∧ IsMinOn functional admissible y
  rintro ⟨y, ⟨hy, hy0⟩, hyb, hmin⟩
  have yc := hy.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp
    (yc 0 (show 0 ∈ Icc 0 b from ⟨le_rfl,bpos.le⟩)) (1/2) (by norm_num)
  let a := min (δ/2) (b/2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hab : a < b := (min_le_right _ _).trans_lt (by linarith [bpos])
  have ya (x : ℝ) (hx : x ∈ Icc 0 a) : 1/2 < y x := by
    have hh := hδ' (show x ∈ Icc 0 b from ⟨hx.1,hx.2.trans hab.le⟩)
      (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    rw [Real.dist_eq, hy0, abs_lt] at hh
    linarith [hh.1]
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousWithinAt_iff.mp
    (yc b (show b ∈ Icc 0 b from ⟨bpos.le,le_rfl⟩)) (c/4) (div_pos cpos (by norm_num))
  let d := b - min (ρ/2) ((b-a)/2)
  have hdb : d < b := sub_lt_self _ (lt_min (by positivity) (by linarith))
  have had : a < d := by
    dsimp [d]
    linarith [min_le_right (ρ/2) ((b-a)/2)]
  have yd (x : ℝ) (hx : x ∈ Icc d b) : y x ≤ c/4 := by
    have hh := hρ' (show x ∈ Icc 0 b from ⟨ha.le.trans (had.le.trans hx.1),hx.2⟩) (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      dsimp [d] at hx
      linarith [hx.1, min_le_left (ρ/2) ((b-a)/2)])
    rw [Real.dist_eq, hyb, sub_zero, abs_lt] at hh
    exact hh.2.le
  let k := (b-d)*c/8
  have hk : 0 < k := div_pos (mul_pos (sub_pos.mpr hdb) cpos) (by norm_num)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num) (show 0 < k/2 by positivity))
  have he1 : ε ≤ 1 := hε'.le.trans (min_le_left _ _)
  have hek : ε < k/2 := hε'.trans_le (min_le_right _ _)
  obtain ⟨η, hη, hη'⟩ := exists_between
    (lt_min (div_pos cpos (by norm_num : (0:ℝ) < 4)) (show 0 < a*k/100 by positivity))
  have hηc : η ≤ c/4 := hη'.le.trans (min_le_left _ _)
  have hηk : 100*η < a*k := by linarith [hη'.trans_le (min_le_right _ _)]
  let f : ℝ → ℝ := fun x => φ η (z ε x-y x)
  let u : ℝ → ℝ := fun x => y x+f x
  let Y := derivWithin y (Icc 0 b)
  let U := derivWithin u (Icc 0 b)
  let V : ℝ → ℝ := fun x => -(z ε x)/r ε x
  let F : ℝ → ℝ := fun x => θ η (z ε x-y x)*(V x-Y x)
  have hf : ContDiffOn ℝ 1 f (Icc 0 b) :=
    (φ_cd η).comp_contDiffOn ((z_cd hε).sub hy)
  have hu : ContDiffOn ℝ 1 u (Icc 0 b) := hy.add hf
  have fzero (x : ℝ) (hx : x ∈ Icc 0 a) : f x = 0 := by
    apply φ_zero hη
    exact sub_nonpos.mpr ((z_bounds hε he1 ⟨hx.1,hx.2.trans hab.le⟩).2.trans (ya x hx).le)
  have hu0 : u 0 = 1 := by
    dsimp [u]
    rw [fzero 0 ⟨le_rfl,ha.le⟩,hy0,add_zero]
  have hopt : functional y ≤ functional u := hmin (show u ∈ admissible from ⟨hu,hu0⟩)
  rw [func_repr,func_repr] at hopt
  change (∫ x in (0:ℝ)..b, L x (y x) (Y x)) ≤ ∫ x in (0:ℝ)..b, L x (u x) (U x) at hopt
  have yint := L_int hy
  have uint := L_int hu
  have h₀a : uIcc 0 a ⊆ uIcc 0 b := by
    rw [uIcc_of_le ha.le,uIcc_of_le bpos.le]
    exact Icc_subset_Icc le_rfl hab.le
  have hab' : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hab.le,uIcc_of_le bpos.le]
    exact Icc_subset_Icc ha.le le_rfl
  have hyab := yint.mono_set hab'
  have huab := uint.mono_set hab'
  have hsame : (∫ x in (0:ℝ)..a, L x (u x) (U x)) =
      ∫ x in (0:ℝ)..a, L x (y x) (Y x) := by
    apply le_antisymm <;> apply intervalIntegral.integral_mono_on_of_le_Ioo ha.le
    · exact uint.mono_set h₀a
    · exact yint.mono_set h₀a
    · intro x hx
      have hxy : u =ᶠ[nhds x] y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        simp [u, fzero t (Ioo_subset_Icc_self ht)]
      have hxx : x ∈ Ioo 0 b := ⟨hx.1,hx.2.trans hab⟩
      have hUY : U x = Y x :=
        (y_deriv hu hxx).deriv.symm.trans (hxy.deriv_eq.trans (y_deriv hy hxx).deriv)
      rw [hxy.eq_of_nhds, hUY]
    · exact yint.mono_set h₀a
    · exact uint.mono_set h₀a
    · intro x hx
      have hxy : u =ᶠ[nhds x] y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        simp [u, fzero t (Ioo_subset_Icc_self ht)]
      have hxx : x ∈ Ioo 0 b := ⟨hx.1,hx.2.trans hab⟩
      have hUY : U x = Y x :=
        (y_deriv hu hxx).deriv.symm.trans (hxy.deriv_eq.trans (y_deriv hy hxx).deriv)
      rw [hxy.eq_of_nhds, hUY]
  have hn := intervalIntegral.integral_add_adjacent_intervals (yint.mono_set h₀a) hyab
  have hm := intervalIntegral.integral_add_adjacent_intervals (uint.mono_set h₀a) huab
  rw [← hn, ← hm, hsame] at hopt
  have hnon : 0 ≤ ∫ x in a..b, L x (u x) (U x) - L x (y x) (Y x) := by
    rw [intervalIntegral.integral_sub huab hyab]
    linarith
  have fd (x : ℝ) (hx : x ∈ Ioo 0 b) : HasDerivAt f (F x) x :=
    (φ_deriv η _).comp x ((z_deriv hε hx.2.le).sub (y_deriv hy hx))
  have hU (x : ℝ) (hx : x ∈ Ioo 0 b) : U x = Y x+F x :=
    (y_deriv hu hx).unique ((y_deriv hy hx).add (fd x hx))
  have hfcont := hf.continuousOn
  have fcontab : ContinuousOn f (Icc a b) := hfcont.mono (Icc_subset_Icc ha.le le_rfl)
  have hfint : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have RHScont : ContinuousOn (fun x => P ε x*f x+p ε x*F x) (Icc a b) := by
    have hyc : ContinuousOn y (Icc a b) := yc.mono (Icc_subset_Icc ha.le le_rfl)
    have hzc : ContinuousOn (z ε) (Icc a b) := (z_cd hε).continuousOn.mono (Icc_subset_Icc ha.le le_rfl)
    have hY : ContinuousOn Y (Icc a b) :=
      (hy.continuousOn_derivWithin (uniqueDiffOn_Icc bpos) (by norm_num)).mono
        (Icc_subset_Icc ha.le le_rfl)
    have hw : ContinuousOn w (Icc a b) := fun x hx =>
      (w_deriv ⟨ha.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
    have hs (x : ℝ) (hx : x ∈ Icc a b) : Real.sin x ≠ 0 :=
      (trig ⟨ha.trans_le hx.1,hx.2⟩).1.ne'
    have hA (x : ℝ) (hx : x ∈ Icc a b) : √(1+(b+ε-x)/400) ≠ 0 :=
      (Real.sqrt_pos.2 (by linarith [hx.2])).ne'
    have hD (x : ℝ) (hx : x ∈ Icc a b) : 800*(1+(b+ε-x)/400) ≠ 0 := by
      have hh : 0 < 1+(b+ε-x)/400 := by linarith [hx.2]
      exact (mul_pos (by norm_num) hh).ne'
    have hr (x : ℝ) (hx : x ∈ Icc a b) : r ε x ≠ 0 :=
      (Ar_bounds hε he1 ⟨ha.le.trans hx.1,hx.2⟩).1.ne'
    have hrc : Continuous (r ε) := by unfold r; fun_prop
    have hAc : ContinuousOn (A ε) (Icc a b) :=
      (by fun_prop : ContinuousOn (fun x => √(1+(b+ε-x)/400)) (Icc a b)).inv₀ hA
    have hPc : ContinuousOn (P ε) (Icc a b) := by
      unfold P D
      exact (hAc.div Real.continuous_sin.continuousOn hs).sub
        (hw.mul (hAc.div (by fun_prop) hD))
    have hpc : ContinuousOn (p ε) (Icc a b) := continuousOn_const.sub (hw.mul hAc)
    have hV : ContinuousOn V (Icc a b) := hzc.neg.div hrc.continuousOn hr
    have hF : ContinuousOn F (Icc a b) := by unfold F θ; fun_prop
    exact (hPc.mul fcontab).add (hpc.mul hF)
  have hR : IntervalIntegrable (fun x => P ε x*f x+p ε x*F x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab.le]
  have hFTC : (∫ x in a..b, P ε x*f x+p ε x*F x) = p ε b*f b := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (f := fun x => p ε x*f x)
      (show ContinuousOn (fun x => p ε x*f x) (Icc a b) from
        (show ContinuousOn (p ε) (Icc a b) from fun x hx =>
          (p_deriv hε ⟨ha.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt).mul fcontab)
      (fun x hx => (p_deriv hε ⟨ha.trans hx.1,hx.2.le⟩).mul (fd x ⟨ha.trans hx.1,hx.2⟩)) hR
    rw [fzero a ⟨ha.le,le_rfl⟩,mul_zero,sub_zero] at hh
    exact hh
  have hpoint (x : ℝ) (hx : x ∈ Ioo a b) :
      L x (u x) (U x) - L x (y x) (Y x) ≤
        (P ε x*f x+p ε x*F x) + (-(1/4:ℝ))*f x + 16*η/a := by
    have hx' : x ∈ Ioo 0 b := ⟨ha.trans hx.1,hx.2⟩
    have hxi : x ∈ Ioc 0 b := ⟨hx'.1,hx'.2.le⟩
    obtain ⟨hr,hr',hA,hA',hunit⟩ := Ar_bounds hε he1 (Ioo_subset_Icc_self hx')
    have hAz : 0 ≤ A ε x := by linarith
    have hAr : A ε x*r ε x ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hA' hr.le]
    have hzv : z ε x = -(r ε x)*V x := by
      dsimp [V]
      field_simp
    have hv : V x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [(z_bounds hε he1 (Ioo_subset_Icc_self hx')).1,cpos]) hr.le
    have hh := L_compare x (y x) (Y x) (z ε x) (V x) (r ε x) (A ε x) η
      (w_bounds hxi).1 hr.le hAz hAr hunit hzv hv hη
    rw [hU x hx']
    change L x (y x+f x) (Y x+F x) - L x (y x) (Y x) ≤ _
    have hh' : L x (y x+f x) (Y x+F x) - L x (y x) (Y x) ≤
        q ε x*f x+p ε x*F x+2*w x*η := hh
    have hf0 : 0 ≤ f x := (φ_bounds hη _).2.2.1
    have hres := mul_le_mul_of_nonneg_right (residual hε he1 hxi) hf0
    have huw := mul_le_mul_of_nonneg_right (w_upper ha (Ioo_subset_Icc_self hx)) hη.le
    rw [div_mul_eq_mul_div] at huw
    have hres' : q ε x*f x ≤ P ε x*f x+(-(1/4:ℝ))*f x := by
      rw [sub_mul] at hres
      linarith only [hres]
    calc
      _ ≤ q ε x*f x+p ε x*F x+2*w x*η := hh'
      _ ≤ (P ε x*f x+p ε x*F x)+(-(1/4:ℝ))*f x+16*η/a := by
        have h₂ : 2*w x*η ≤ 16*η/a := by
          calc
            _ = 2*(w x*η) := by ring
            _ ≤ 2*(8*η/a) := mul_le_mul_of_nonneg_left huw (by norm_num)
            _ = _ := by ring
        linarith only [hres',h₂]
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hab.le (huab.sub hyab)
    ((hR.add (hfint.const_mul _)).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hR.add (hfint.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add hR (hfint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hFTC, smul_eq_mul] at hle
  have hfd : (b-d)*(c/2) ≤ ∫ x in a..b, f x := by
    have h₁ : 0 ≤ ∫ x in a..d, f x := intervalIntegral.integral_nonneg had.le
      (fun x hx => (φ_bounds hη (z ε x-y x)).2.2.1)
    have hdint : IntervalIntegrable f volume d b := hfint.mono_set (by
      rw [uIcc_of_le hdb.le,uIcc_of_le hab.le]
      exact Icc_subset_Icc had.le le_rfl)
    have haint : IntervalIntegrable f volume a d := hfint.mono_set (by
      rw [uIcc_of_le had.le,uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hdb.le)
    have h₂ := intervalIntegral.integral_mono_on hdb.le intervalIntegrable_const hdint
      (f := fun _ => c/2) (fun x hx => by
        have hh := (φ_bounds hη (z ε x-y x)).2.2.2.2.1
        have hz := (z_bounds hε he1 ⟨ha.le.trans (had.le.trans hx.1),hx.2⟩).1
        linarith [yd x hx])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [← intervalIntegral.integral_add_adjacent_intervals haint hdint]
    linarith
  have hfb0 : 0 ≤ f b := (φ_bounds hη _).2.2.1
  have hfb1 : f b ≤ 1 := by
    have h := (φ_bounds hη (z ε b-y b)).2.2.2.1
    rw [hyb,sub_zero,max_eq_left (by linarith [(z_bounds hε he1 ⟨bpos.le,le_rfl⟩).1,cpos])] at h
    change φ η (z ε b-y b) ≤ 1
    rw [hyb,sub_zero]
    linarith [(z_bounds hε he1 ⟨bpos.le,le_rfl⟩).2]
  have hpb : p ε b*f b ≤ ε :=
    (mul_le_mul_of_nonneg_right (p_end hε he1) hfb0).trans (by simpa using mul_le_mul_of_nonneg_left hfb1 hε.le)
  have herror : (b-a)*(16*η/a) < k/2 := by
    have hh : 16*η/a <  k/4 := (div_lt_iff₀ ha).2 (by nlinarith)
    have hhh := mul_lt_mul_of_pos_left hh (sub_pos.mpr hab)
    nlinarith [mul_le_mul_of_nonneg_right (show b-a ≤ 2 by linarith [blt]) (show 0 ≤ k/4 by positivity)]
  dsimp [k] at hek herror
  linarith
