import OMAStatements.S_mo_107100
open OMA.S_mo_107100
open MeasureTheory Set Complex
open scoped SchwartzMap ContDiff ComplexConjugate
namespace MO107100

noncomputable def e : Config 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)

lemma emp : MeasurePreserving e volume volume :=
  volume_preserving_piUnique (fun _ : Fin 1 => ℝ)

noncomputable def q (a : ℝ) : Polynomial ℂ :=
  -Polynomial.C (Real.pi : ℂ) * (Polynomial.X - Polynomial.C (a : ℂ)) ^ 2 +
    Polynomial.C (2 * (Real.pi : ℂ) * a * I) * Polynomial.X

noncomputable def packet (a x : ℝ) : ℂ := exp ((q a).eval (x : ℂ))

lemma packet_exp (a x : ℝ) : packet a x =
    exp (↑(-Real.pi * (x-a)^2) + ↑(2*Real.pi*a*x) * I) := by
  simp [packet, q]
  ring_nf

lemma hpder (p : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p.eval (y : ℂ)) (p.derivative.eval (x : ℂ)) x := by
  simpa using (p.hasDerivAt (x : ℂ)).comp_ofReal

lemma pbound (a : ℝ) (k : ℕ) (p : Polynomial ℂ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖^k * ‖p.eval (x : ℂ) * packet a x‖ ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨D,hD⟩ := hr
    refine ⟨B+D, fun x => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (hB x) (hD x))
  | monomial n c =>
    refine ⟨‖c‖ * (k+n).factorial * Real.exp (1+a^2), fun x => ?_⟩
    have h : -Real.pi * (x-a)^2 ≤ -|x| + (1+a^2) := by
      have hp := Real.pi_gt_three
      have hh := mul_nonneg (show 0 ≤ Real.pi-1 by linarith) (sq_nonneg (x-a))
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]
        nlinarith [sq_nonneg (x-2*a), sq_nonneg (x-1)]
      · rw [abs_of_nonpos hx]
        nlinarith [sq_nonneg (x-2*a), sq_nonneg (x+1)]
    rw [Polynomial.eval_monomial, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      packet_exp, Complex.norm_exp]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Real.norm_eq_abs]
    calc
      _ = ‖c‖ * (|x|^(k+n) * Real.exp (-Real.pi*(x-a)^2)) := by rw [pow_add]; ring
      _ ≤ ‖c‖ * (|x|^(k+n) * Real.exp (-|x|+(1+a^2))) := by gcongr
      _ ≤ _ := by
        rw [Real.exp_add]
        have hh := (div_le_iff₀ (show (0:ℝ) < (k+n).factorial by positivity)).mp
          (Real.pow_div_factorial_le_exp _ (abs_nonneg x) (k+n))
        have hm : |x|^(k+n) * Real.exp (-|x|) ≤ (k+n).factorial := by
          rw [Real.exp_neg, ← div_eq_mul_inv]
          apply (div_le_iff₀ (Real.exp_pos _)).2
          simpa [mul_comm] using hh
        calc
          _ = ‖c‖ * (|x|^(k+n) * Real.exp (-|x|)) * Real.exp (1+a^2) := by ring
          _ ≤ _ := by gcongr

lemma packet_iter (a : ℝ) (n : ℕ) :
    ∃ p : Polynomial ℂ, iteratedDeriv n (packet a) =
      fun x : ℝ => p.eval (x : ℂ) * packet a x := by
  induction n with
  | zero => exact ⟨1, by ext x; simp⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.derivative + p * (q a).derivative, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have H := (hpder p x).mul ((hpder (q a) x).cexp)
    rw [show deriv (fun y : ℝ => p.eval (y : ℂ) * packet a y) x = _ from H.deriv]
    simp [packet]
    ring

noncomputable def sPacket (a : ℝ) : 𝓢(ℝ,ℂ) where
  toFun := packet a
  smooth' := by
    change ContDiff ℝ ∞ (packet a)
    rw [show packet a = _ from funext (packet_exp a)]
    apply ContDiff.cexp
    apply ContDiff.add
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    · exact (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_id)).mul contDiff_const
  decay' k n := by
    obtain ⟨p,hp⟩ := packet_iter a n
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp] using pbound a k p


noncomputable def ga (x : ℝ) : ℝ := Real.exp (-2*Real.pi*x^2)
noncomputable def osc (x : ℝ) : ℂ := exp (↑(40*Real.pi*x) * I)
noncomputable def R : ℝ := Real.sqrt 2
noncomputable def K (a b x y z : ℝ) : ℂ :=
  exp (↑(-2*Real.pi*z*y) * I) * packet a (x+z/2) * star (packet b (x-z/2))

lemma conj_exp (z : ℂ) : star (exp z) = exp (star z) := by
  exact (Complex.exp_conj z).symm

lemma K_expand (a b x y z : ℝ) :
    K a b x y z = exp
      (-((Real.pi : ℂ)/2) * (z : ℂ)^2 +
        (↑(Real.pi*(a-b)) + ↑(2*Real.pi*((a+b)/2-y))*I) * z +
        (↑(-Real.pi*((x-a)^2+(x-b)^2)) + ↑(2*Real.pi*(a-b)*x)*I)) := by
  simp only [K, packet_exp, conj_exp, ← Complex.exp_add]
  congr 1
  simp only [star_add, star_mul]
  change (Complex.ofReal (-2*Real.pi*z*y) * I +
    (Complex.ofReal (-Real.pi*(x+z/2-a)^2) + Complex.ofReal (2*Real.pi*a*(x+z/2))*I)) +
    (conj (Complex.ofReal (-Real.pi*(x-z/2-b)^2)) + conj I * conj (Complex.ofReal (2*Real.pi*b*(x-z/2)))) = _
  simp only [Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma Ki (a b x y : ℝ) : Integrable (K a b x y) := by
  rw [show K a b x y = _ from funext (K_expand a b x y)]
  exact integrable_cexp_quadratic (b := (Real.pi : ℂ)/2)
    (by norm_num [Complex.div_re, Complex.normSq]; positivity) _ _

lemma Kint (a b x y : ℝ) : (∫ z, K a b x y z) =
    (R : ℂ) * (ga (x-(a+b)/2) : ℂ) * (ga (y-(a+b)/2) : ℂ) *
      exp (↑(2*Real.pi*(a-b)*(x+(a+b)/2-y)) * I) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : (-( (Real.pi : ℂ)/2)).re < 0 := by
    norm_num [Complex.div_re]
    positivity
  simp_rw [K_expand]
  rw [integral_cexp_quadratic (b := -((Real.pi : ℂ)/2)) hb]
  have hc : ((Real.pi : ℂ) / (-(-((Real.pi : ℂ)/2)))) = 2 := by field_simp
  rw [hc]
  have hr : (2 : ℂ) ^ (1 / 2 : ℂ) = (R : ℂ) := by
    unfold R
    rw [Real.sqrt_eq_rpow]
    rw [Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hr]
  simp only [ga, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring_nf <;> simp [Complex.I_sq] <;> ring


noncomputable def J : Set ℝ := Icc 0 20
noncomputable def wave (x : ℝ) : ℂ := (ga x : ℂ) * osc x
noncomputable def S : ℂ := ∫ x in J, wave x

lemma jc (f : ℝ → ℂ) (h : Continuous f) : IntegrableOn f J :=
  h.continuousOn.integrableOn_compact isCompact_Icc

lemma sine_bound : (1/200000 : ℝ) ≤ S.im := by
  let f : ℝ → ℝ := fun x => ga x * Real.sin (40*Real.pi*x)
  let g : ℝ → ℝ := fun x => ga x * (1-Real.cos (40*Real.pi*x))
  let p : ℝ → ℝ := fun x => ga x * (x/10) * (1-Real.cos (40*Real.pi*x))
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_lt_four
  have fc : Continuous f := by unfold f ga; fun_prop
  have pc : Continuous p := by unfold p ga; fun_prop
  have wc : Continuous wave := by unfold wave osc ga; fun_prop
  have hd (x : ℝ) : HasDerivAt g ((40*Real.pi)*(f x-p x)) x := by
    have H₁ : HasDerivAt ga (ga x * (-4*Real.pi*x)) x := by
      unfold ga
      have h := (((hasDerivAt_id x).fun_pow 2).const_mul (-2*Real.pi)).exp
      convert h using 1 <;> simp [id] <;> ring
    have H₂ := (((hasDerivAt_id x).const_mul (40*Real.pi)).cos.const_sub 1)
    have h := H₁.fun_mul H₂
    have hh : ga x*(-4*Real.pi*x)*(1-Real.cos (40*Real.pi*id x)) +
        ga x*(-(-Real.sin (40*Real.pi*id x)*(40*Real.pi*1))) =
        (40*Real.pi)*(f x-p x) := by simp [f,p]; ring
    rw [← hh]
    exact h
  have h₀ : g 0 = 0 := by simp [g]
  have h₂₀ : g 20 = 0 := by
    have h : Real.cos (40*Real.pi*20) = 1 := by
      rw [show 40*Real.pi*20 = (400:ℕ)*(2*Real.pi) by push_cast; ring]
      simpa [mul_assoc, mul_comm, mul_left_comm] using Real.cos_nat_mul_two_pi 400
    simp [g,h]
  have fi : IntervalIntegrable f volume 0 20 := fc.intervalIntegrable _ _
  have pj : IntervalIntegrable p volume 0 20 := pc.intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((fi.sub pj).const_mul (40*Real.pi))
  rw [h₂₀, h₀, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub fi pj, mul_eq_zero] at hh
  have hh' : (∫ x in (0:ℝ)..20, f x) = ∫ x in (0:ℝ)..20, p x :=
    sub_eq_zero.mp (hh.resolve_left (by positivity))
  have hi : S.im = ∫ x in (0:ℝ)..20, p x := by
    rw [← hh', intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 20)]
    unfold S J
    rw [← integral_Icc_eq_integral_Ioc]
    refine (Complex.imCLM.integral_comp_comm (jc wave wc)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    simp [f, wave, osc, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  have hpos : ∀ x ∈ J, 0 ≤ p x := by
    intro x hx
    dsimp [p]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hx.1 (by norm_num)))
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hlow : ∀ x ∈ Icc (1/80:ℝ) (1/40), (1/1600:ℝ) ≤ p x := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hc : Real.cos (40*Real.pi*x) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · nlinarith [mul_nonneg pi0.le (sub_nonneg.mpr hx.1)]
      · nlinarith [mul_nonneg pi0.le (sub_nonneg.mpr hx.2)]
    have hg : (1/2:ℝ) ≤ ga x := by
      unfold ga
      have hs : x^2 ≤ (1/40:ℝ)^2 := by gcongr; exact hx.2
      have he := Real.add_one_le_exp (-2*Real.pi*x^2)
      nlinarith [mul_nonneg pi0.le (sub_nonneg.mpr hs),
        mul_nonneg (sub_nonneg.mpr pi4.le) (sq_nonneg x)]
    calc
      (1/1600:ℝ) = (1/2)*(1/80/10)*(1:ℝ) := by norm_num
      _ ≤ p x := by dsimp [p]; gcongr <;> linarith [hx.1]
  rw [hi, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 20),
    ← integral_Icc_eq_integral_Ioc]
  have hpJ : IntegrableOn p J := pc.continuousOn.integrableOn_compact isCompact_Icc
  have hs : Icc (1/80:ℝ) (1/40) ⊆ J := by intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm := setIntegral_mono_set hpJ (ae_restrict_of_forall_mem measurableSet_Icc hpos)
    (Filter.Eventually.of_forall hs)
  have hl := setIntegral_mono_on
    (integrableOn_const (by simp : volume (Icc (1/80:ℝ) (1/40)) ≠ ⊤))
    (hpJ.mono_set hs) measurableSet_Icc hlow
  apply le_trans _ (hl.trans hm)
  rw [setIntegral_const, measureReal_def, Real.volume_Icc]
  norm_num

noncomputable def t : ℝ := 1/1000000000000
noncomputable def v : 𝓢(Config 1,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
    (sPacket 10 + (t : ℂ) • sPacket (-10))

lemma v_eval (x : Config 1) :
    v x = packet 10 (e x) + (t:ℂ)*packet (-10) (e x) := rfl

noncomputable def D (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  R * (ga (p.1-a) * ga (p.2-a))
noncomputable def X (p : ℝ × ℝ) : ℂ := wave p.1 * star (wave p.2)
noncomputable def W (p : ℝ × ℝ) : ℝ := D 10 p + t^2 * D (-10) p + (2*t*R)* (X p).re

lemma w_eval (x y : Config 1) : wigner v x y = W (e x, e y) := by
  unfold wigner
  have he (f : ℝ → ℂ) := emp.integral_comp e.toHomeomorph.measurableEmbedding f
  have hz (z : Config 1) :
      exp (↑(-2*Real.pi*∑ i : Fin 1, z i*y i)*I) *
        v (x+(1/2:ℝ) • z) * star (v (x-(1/2:ℝ) • z)) =
      (K 10 10 (e x) (e y) (e z) +
        (t : ℂ)^2 * K (-10) (-10) (e x) (e y) (e z) +
        (t : ℂ) * K 10 (-10) (e x) (e y) (e z) +
        (t : ℂ) * K (-10) 10 (e x) (e y) (e z)) := by
    simp only [v_eval, map_add, map_sub, map_smul, smul_eq_mul, Fin.sum_univ_one,
      K, star_add, star_mul]
    rw [show z 0 * y 0 = e z * e y from rfl, ← mul_assoc (-2*Real.pi),
      show (1/2:ℝ)*e z = e z/2 by ring]
    have ht : star (t : ℂ) = t := Complex.conj_ofReal _
    rw [ht]
    ring
  simp_rw [hz]
  rw [he (fun z => K 10 10 (e x) (e y) z +
    (t : ℂ)^2 * K (-10) (-10) (e x) (e y) z +
    (t : ℂ) * K 10 (-10) (e x) (e y) z +
    (t : ℂ) * K (-10) 10 (e x) (e y) z)]
  have hi (a b : ℝ) := Ki a b (e x) (e y)
  let A := K 10 10 (e x) (e y)
  let B := fun z => (t : ℂ)^2 * K (-10) (-10) (e x) (e y) z
  let P := fun z => (t : ℂ) * K 10 (-10) (e x) (e y) z
  let Q := fun z => (t : ℂ) * K (-10) 10 (e x) (e y) z
  have hA : Integrable A := hi 10 10
  have hB : Integrable B := (hi (-10) (-10)).const_mul _
  have hP : Integrable P := (hi 10 (-10)).const_mul _
  have hQ : Integrable Q := (hi (-10) 10).const_mul _
  change (∫ z, (A+B+P+Q) z).re = _
  simp only [Pi.add_apply]
  rw [integral_add (f := fun z => A z+B z+P z) (g := Q) ((hA.add hB).add hP) hQ,
    integral_add (f := fun z => A z+B z) (g := P) (hA.add hB) hP, integral_add (f := A) (g := B) hA hB]
  dsimp only [A,B,P,Q]
  simp_rw [integral_const_mul, Kint]
  have hplus (r : ℝ) : exp (↑(40*Real.pi*r)*I) = osc r := rfl
  have ha : (10+10:ℝ)/2 = 10 := by norm_num
  have hb : ((-10)+(-10):ℝ)/2 = -10 := by norm_num
  have hc : (10+(-10):ℝ)/2 = 0 := by norm_num
  have hd : ((-10)+10:ℝ)/2 = 0 := by norm_num
  simp only [ha,hb,hc,hd,sub_self,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    sub_zero,add_zero]
  have hx : (X (e x,e y)) =
    (ga (e x) : ℂ) * (ga (e y) : ℂ) * exp (↑(40*Real.pi*(e x-e y))*I) := by
    simp only [X,wave,osc,Prod.fst,Prod.snd,star_mul]
    change _ * _ * (conj (exp (↑(40*Real.pi*e y)*I)) * conj (↑(ga (e y)))) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofReal]
    rw [show (↑(40*Real.pi*e y):ℂ) * -I = -(↑(40*Real.pi*e y)*I) by ring]
    rw [show (↑(40*Real.pi*(e x-e y)):ℂ)*I =
      ↑(40*Real.pi*e x)*I + -(↑(40*Real.pi*e y)*I) by push_cast; ring, Complex.exp_add]
    ring
  rw [W, hx]
  have hm : 2*Real.pi*(10-(-10))*(e x-e y) = 40*Real.pi*(e x-e y) := by ring
  have hn : 2*Real.pi*((-10)-10)*(e x-e y) = -(40*Real.pi*(e x-e y)) := by ring
  rw [hm, hn]
  rw [show (↑(-(40*Real.pi*(e x-e y))):ℂ)*I =
    conj ((↑(40*Real.pi*(e x-e y)):ℂ)*I) by rw [Complex.ofReal_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
    Complex.exp_conj]
  simp [D,Complex.mul_re,Complex.mul_im, pow_two]
  ring

lemma boxProd {L : Type*} [RCLike L] (f g : ℝ → L) :
    (∫ p in J ×ˢ J, f p.1*g p.2) = (∫ x in J, f x)*(∫ x in J, g x) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

noncomputable def δ : ℝ := 1/1000000000000000000000000000000

lemma tiny : Real.exp (-100*Real.pi) ≤ δ := by
  have hp := Real.pi_gt_three
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-(300:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 ^ (300:ℕ))⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    _ ≤ ((2:ℝ)^(300:ℕ))⁻¹ := by
      apply inv_anti₀ (by positivity)
      gcongr
    _ ≤ _ := by
      unfold δ
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast (show (1000000000000000000000000000000:ℕ) ≤ 2^300 by decide)

lemma Rsq : R^2 = 2 := Real.sq_sqrt (by norm_num)
lemma Rbounds : 1 ≤ R ∧ R ≤ 2 := by
  have := Rsq
  have h : 0 ≤ R := Real.sqrt_nonneg _
  constructor <;> nlinarith

lemma gai : Integrable ga := by
  unfold ga
  convert integrable_exp_neg_mul_sq (show 0 < 2*Real.pi by positivity) using 1
  funext x
  congr 1
  ring

lemma ga_int : (∫ x, ga x) = 1/R := by
  have h : Real.pi / (2*Real.pi) = (1:ℝ)/2 := by field_simp [Real.pi_ne_zero]
  have h' : (fun x => ga x) = fun x => Real.exp (-(2*Real.pi)*x^2) := by
    funext x; unfold ga; congr 1; ring
  rw [h', integral_gaussian, h, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  simp [R]

lemma ga_shift (a : ℝ) : Integrable (fun x => ga (x-a)) :=
  gai.comp_sub_right a

lemma mass : 1/R - δ ≤ ∫ x in J, ga (x-10) := by
  let L : Set ℝ := Icc (-10) 10
  have hm : MeasurePreserving (fun x : ℝ => x-10) volume volume :=
    measurePreserving_sub_right volume 10
  have hpre : (fun x : ℝ => x-10) ⁻¹' L = J := by
    ext x
    change (-10 ≤ x-10 ∧ x-10 ≤ 10) ↔ (0 ≤ x ∧ x ≤ 20)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hme : MeasurableEmbedding (fun x : ℝ => x-10) :=
    (Homeomorph.subRight (10:ℝ)).measurableEmbedding
  have htr := (hm.restrict_preimage (s := L) measurableSet_Icc).integral_comp hme ga
  rw [hpre] at htr
  rw [htr]
  have hg : Integrable (fun x : ℝ => Real.exp (-Real.pi*x^2)) := by
    exact integrable_exp_neg_mul_sq Real.pi_pos
  have hg1 : (∫ x : ℝ, Real.exp (-Real.pi*x^2)) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have ht : (∫ x in Lᶜ, ga x) ≤ δ := by
    calc
      _ ≤ ∫ x in Lᶜ, δ * Real.exp (-Real.pi*x^2) := by
        apply setIntegral_mono_on gai.integrableOn (hg.const_mul _).integrableOn measurableSet_Icc.compl
        intro x hx
        have hx' : 100 ≤ x^2 := by
          change ¬ (-10 ≤ x ∧ x ≤ 10) at hx
          push_neg at hx
          rcases le_total (-10:ℝ) x with h|h
          · have := hx h
            nlinarith
          · nlinarith
        unfold ga
        rw [show -2*Real.pi*x^2 = -Real.pi*x^2 + -Real.pi*x^2 by ring, Real.exp_add]
        have h : Real.exp (-Real.pi*x^2) ≤ δ :=
          (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx')])).trans tiny
        exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ ≤ ∫ x : ℝ, δ * Real.exp (-Real.pi*x^2) := by
        exact setIntegral_le_integral (hg.const_mul _) (Filter.Eventually.of_forall fun x => by
          unfold δ; positivity)
      _ = δ := by rw [integral_const_mul, hg1, mul_one]
  have := integral_add_compl (s := L) measurableSet_Icc gai
  rw [ga_int] at this
  linarith

lemma packet_norm (a x : ℝ) : ‖packet a x‖ = Real.exp (-Real.pi*(x-a)^2) := by
  rw [packet_exp, Complex.norm_exp]
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma norm_upper (x : ℝ) :
    ‖packet 10 x + (t : ℂ)*packet (-10) x‖^2 ≤
      ga (x-10) + t^2 * ga (x-(-10)) + (2*t*δ) * ga x := by
  have ht : 0 ≤ t := by unfold t; positivity
  have h := norm_add_le (packet 10 x) ((t : ℂ)*packet (-10) x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, packet_norm, packet_norm] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  have hsq (a : ℝ) : Real.exp (-Real.pi*(x-a)^2)^2 = ga (x-a) := by
    rw [pow_two, ← Real.exp_add]
    unfold ga
    congr 1
    ring
  have hcross : Real.exp (-Real.pi*(x-10)^2) * Real.exp (-Real.pi*(x-(-10))^2) ≤ δ*ga x := by
    rw [← Real.exp_add, show -Real.pi*(x-10)^2 + -Real.pi*(x-(-10))^2 =
      -100*Real.pi*2 + (-2*Real.pi*x^2) by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (Real.exp_le_exp.mpr (by linarith [Real.pi_pos])).trans tiny
  linear_combination (2*t) * hcross + hsq 10 + t^2 * hsq (-10)

lemma Nbound : (∫ x : ℝ, ‖packet 10 x + (t : ℂ)*packet (-10) x‖^2) ≤
    (1+t^2+2*t*δ)/R := by
  have hi : Integrable (fun x : ℝ => ga (x-10) + t^2*ga (x-(-10)) + (2*t*δ)*ga x) :=
    ((ga_shift 10).add ((ga_shift (-10)).const_mul _)).add (gai.const_mul _)
  have hl : Integrable (fun x : ℝ => ‖packet 10 x + (t : ℂ)*packet (-10) x‖^2) := by
    apply hi.mono' (by
      have hh : Continuous (fun x : ℝ => ‖packet 10 x + (t : ℂ)*packet (-10) x‖^2) := by
        simp_rw [packet_exp]
        fun_prop
      exact hh.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_upper x
  refine (integral_mono hl hi norm_upper).trans_eq ?_
  rw [integral_add (f := fun x => ga (x-10) + t^2*ga (x-(-10)))
    (g := fun x => (2*t*δ)*ga x) ((ga_shift 10).add ((ga_shift (-10)).const_mul _)) (gai.const_mul _),
    integral_add (f := fun x => ga (x-10)) (g := fun x => t^2*ga (x-(-10)))
      (ga_shift 10) ((ga_shift (-10)).const_mul _)]
  simp_rw [integral_const_mul, integral_sub_right_eq_self, ga_int]
  ring

lemma Wbound : (1+t^2+2*t*δ)/R < ∫ p in J ×ˢ J, W p := by
  have hc : IsCompact (J ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have di (a : ℝ) : IntegrableOn (D a) (J ×ˢ J) := by
    have H : Continuous (D a) := by unfold D ga; fun_prop
    exact H.continuousOn.integrableOn_compact hc
  have wc : Continuous wave := by unfold wave osc ga; fun_prop
  have xc : Continuous X := (wc.comp continuous_fst).mul (continuous_star.comp (wc.comp continuous_snd))
  have xi : IntegrableOn X (J ×ˢ J) := xc.continuousOn.integrableOn_compact hc
  have xr : IntegrableOn (fun p => (X p).re) (J ×ˢ J) :=
    (Complex.continuous_re.comp xc).continuousOn.integrableOn_compact hc
  have hD (a : ℝ) : (∫ p in J ×ˢ J, D a p) =
      R * (∫ x in J, ga (x-a))^2 := by
    simp only [D]
    rw [integral_const_mul, boxProd (fun x => ga (x-a)) (fun x => ga (x-a)), pow_two]
  have hX : (∫ p in J ×ˢ J, (X p).re) = S.re^2+S.im^2 := by
    change (∫ p in J ×ˢ J, Complex.reCLM (X p)) = _
    rw [Complex.reCLM.integral_comp_comm xi]
    change (∫ p in J ×ˢ J, X p).re = _
    simp only [X]
    rw [boxProd wave (fun x => star (wave x))]
    have h : (∫ x in J, star (wave x)) = star S := integral_conj
    rw [h]
    change (S * conj S).re = _
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hd : IntegrableOn (fun p => D 10 p+t^2*D (-10) p) (J ×ˢ J) :=
    (di 10).add ((di (-10)).const_mul (t^2))
  unfold W
  rw [integral_add (f := fun p => D 10 p+t^2*D (-10) p) (g := fun p => (2*t*R)*(X p).re)
      hd (xr.const_mul (2*t*R)),
    integral_add (f := D 10) (g := fun p => t^2*D (-10) p)
      (di 10) ((di (-10)).const_mul (t^2)), integral_const_mul, integral_const_mul, hD, hD, hX]
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) Rbounds.1
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hR : R * (1/R) = 1 := by field_simp
  have hm0 : 0 ≤ 1/R-δ := by
    have hh : (1/2:ℝ) ≤ 1/R := one_div_le_one_div_of_le hr Rbounds.2
    unfold δ
    linarith
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 mass 2) hr.le
  have hm' : 1/R-2*δ ≤ R * (∫ x in J, ga (x-10))^2 := by
    refine le_trans ?_ hm
    nlinarith [mul_nonneg hr.le (sq_nonneg δ), congrArg (fun y : ℝ => y*(1/R)) hR,
      congrArg (fun y : ℝ => y*δ) hR]
  have hn : (1+t^2+2*t*δ)/R ≤ 1/R + (t^2+2*t*δ) := by
    rw [add_assoc (1:ℝ) (t^2) (2*t*δ), add_div]
    exact add_le_add (le_refl (1/R))
      (div_le_self (add_nonneg (sq_nonneg t) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) hd))
        Rbounds.1)
  have hS : (1/200000:ℝ)^2 ≤ S.re^2+S.im^2 :=
    (pow_le_pow_left₀ (by norm_num) sine_bound 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hc' : (2*t)*(1/200000:ℝ)^2 ≤ (2*t*R)*(S.re^2+S.im^2) := by
    calc
      _ ≤ (2*t)*(S.re^2+S.im^2) := by gcongr
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left Rbounds.1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
        rw [mul_one] at h
        exact mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hother : 0 ≤ t^2 * (R * (∫ x in J, ga (x- -10)) ^ 2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hr.le (sq_nonneg _))
  have hnum : t^2+2*t*δ+2*δ < 2*t*(1/200000:ℝ)^2 := by norm_num [t,δ]
  linarith

end MO107100

open MO107100

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107100.main) := by
  intro h
  let L : (Config 1 × Config 1) →ₗ[ℝ] ℝ × ℝ :=
    e.toLinearEquiv.toLinearMap.prodMap e.toLinearEquiv.toLinearMap
  let C := L ⁻¹' (J ×ˢ J)
  have hv : Convex ℝ C := ((convex_Icc 0 20).prod (convex_Icc 0 20)).linear_preimage L
  have hi := h 1 C hv v
  have mp : MeasurePreserving (fun p : Config 1 × Config 1 => (e p.1,e p.2)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact emp.prod emp
  have me : MeasurableEmbedding (fun p : Config 1 × Config 1 => (e p.1,e p.2)) :=
    (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding
  have hs : MeasurableSet (J ×ˢ J) := measurableSet_Icc.prod measurableSet_Icc
  have hW := (mp.restrict_preimage hs).integral_comp me W
  have hvW : (∫ p in C, wigner v p.1 p.2) = ∫ p in J ×ˢ J, W p := by
    simp_rw [w_eval]
    exact hW
  rw [hvW] at hi
  simp_rw [v_eval] at hi
  rw [emp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => ‖packet 10 x + (t : ℂ)*packet (-10) x‖^2)] at hi
  exact (not_lt_of_ge (hi.trans Nbound)) Wbound
