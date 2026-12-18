import OMAStatements.S_mo_337774
import Mathlib
open Complex Metric Set Filter Topology OMA.S_mo_337774
noncomputable section
namespace OMA_Helpers

lemma lower : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, s.re = 3/2 → 1 ≤ ‖riemannZeta s‖ * B := by
  let f := fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)
  let a : ℂ := 3/2
  have ha : a.re = 3/2 := by norm_num [a]
  have h : Summable (LSeries.term f a) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by linarith)
  refine ⟨(∑' n, ‖LSeries.term f a n‖) + 1, by positivity, fun s hs => ?_⟩
  have hr : 1 < s.re := by linarith
  have e := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hr
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hr] at e
  have b (n : ℕ) : ‖LSeries.term f s n‖ = ‖LSeries.term f a n‖ := by
    simp only [LSeries.norm_term_eq, hs, ha]
  calc
    1 = ‖riemannZeta s‖ * ‖LSeries f s‖ := by rw [← norm_mul, e, norm_one]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have t := h.norm.congr (fun n => (b n).symm)
      exact (norm_tsum_le_tsum_norm t).trans ((tsum_congr b).le.trans (by linarith))

def w (d : ℝ) (n : ℕ) := ((n : ℝ)+1) ^ (-d-1)

lemma sw {d : ℝ} (hd : 0 < d) : Summable (w d) := by
  unfold w
  simpa using! (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow.mpr (by linarith : -d-1 < -1))

def P (s : ℂ) (x : ℝ) := (x : ℂ) ^ (1-s) / (1-s)

def E (n : ℕ) (s : ℂ) :=
  let x := (n : ℝ)+1
  (x : ℂ) ^ (-s) - (P s (x+1) - P s x)

lemma mv {f g : ℝ → ℂ} {I : Set ℝ} {C x y : ℝ}
    (d : ∀ t ∈ I, HasDerivAt f (g t) t) (b : ∀ t ∈ I, ‖g t‖ ≤ C)
    (h : Convex ℝ I) (hx : x ∈ I) (hy : y ∈ I) :
    ‖f y - f x‖ ≤ C * ‖y-x‖ :=
  h.norm_image_sub_le_of_norm_deriv_le (fun t ht => (d t ht).differentiableAt)
    (fun t ht => by rw [(d t ht).deriv]; exact b t ht) hx hy

lemma eb {d : ℝ} (hd : 0 < d) (n : ℕ) {s : ℂ} (hs : d ≤ s.re) (hne : s ≠ 1) :
    ‖E n s‖ ≤ ‖s‖ * w d n := by
  let x := (n : ℝ)+1
  let I := Icc x (x+1)
  have hx : 1 ≤ x := by unfold x; simp
  have D (c : ℂ) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun y : ℝ => (y : ℂ)^c) (c * (t : ℂ)^(c-1)) t := by
    have h : (t : ℂ) ∈ slitPlane := Or.inl (by simp; linarith [ht.1])
    simpa using ((hasDerivAt_id' (t : ℂ)).cpow_const (c := c) h).comp_ofReal
  let B := ‖s‖ * w d n
  have bp : 0 ≤ B := by unfold B w; positivity
  have xi : x ∈ I := ⟨le_rfl, by linarith⟩
  let F := fun t : ℝ => P s t - (t : ℂ) * (x : ℂ)^(-s)
  have fd (t : ℝ) (ht : t ∈ I) : HasDerivAt F ((t : ℂ)^(-s) - (x : ℂ)^(-s)) t := by
    have dt : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
    have h := ((D (1-s) t ht).div_const (1-s)).sub (dt.mul_const ((x : ℂ)^(-s)))
    rw [show 1-s-1 = -s by ring, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hne)), one_mul] at h
    exact h
  have b (u : ℝ) (hu : u ∈ I) : ‖-s * (u : ℂ)^(-s-1)‖ ≤ B := by
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1] : 0 < u)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (hx.trans hu.1)
      (by simp; linarith : (-s-1).re ≤ -d-1)).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) hu.1 (by linarith))
  have h := mv fd (C := B) (fun t ht => (mv (D (-s)) b (convex_Icc _ _) xi ht).trans
    (mul_le_of_le_one_right bp (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))) (convex_Icc _ _)
      xi (right_mem_Icc.mpr (by linarith))
  rw [show x+1-x = 1 by ring, norm_one, mul_one] at h
  rw [show E n s = -(F (x+1)-F x) by dsimp [F, x, E]; push_cast; ring, norm_neg]
  exact h

def H (s : ℂ) := (∑' n, E n s) - P s 1

lemma heq {s : ℂ} (hs : 1 < s.re) : H s = riemannZeta s := by
  have hn : s ≠ 1 := by intro e; norm_num [e] at hs
  let f := fun n : ℕ => 1 / (n : ℂ)^s
  have h : HasSum (fun n => f (n+1)) (riemannZeta s) := by
    apply (hasSum_nat_add_iff 1).mpr
    have ht := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (left_mem_Icc.mpr zero_le_one) hs
    have sn : s ≠ 0 := by intro e; norm_num [e] at hs
    simpa [f, zero_cpow sn, HurwitzZeta.hurwitzZeta_zero] using ht
  let p := fun n : ℕ => P s (n+1)
  have pl : Tendsto p atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro n
      linarith
    have t := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re-1)).comp l
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert (t.div_const ‖1-s‖) using 1
    · ext n
      dsimp [p,P]
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [neg_sub]
    · simp
  have su : Summable (fun n => E n s) :=
    ((sw zero_lt_one).mul_left ‖s‖).of_norm_bounded (fun n => eb zero_lt_one n hs.le hn)
  have t := h.tendsto_sum_nat.sub (pl.sub (tendsto_const_nhds (x := p 0)))
  have eq := tendsto_nhds_unique su.hasSum.tendsto_sum_nat
    (show Tendsto (fun k => ∑ n ∈ Finset.range k, E n s) atTop (𝓝 (riemannZeta s - (0 - p 0))) from by
      apply t.congr
      intro k
      change (∑ n ∈ Finset.range k, f (n+1)) - (p k - p 0) = _
      rw [← Finset.sum_range_sub p, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      simp [E, f, p, cpow_neg])
  simp [H, eq, p]

lemma upper {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {t : ℝ} (ht : 3 ≤ |t|) :
    let c := stripPoint (3/2) t
    let U := ball c (3/2-d)
    AnalyticOnNhd ℂ riemannZeta U ∧ ∀ z ∈ U,
      ‖riemannZeta z‖ ≤ (2 * (∑' n, w d n) + 1) * |t| := by
  intro c U
  have info (z : ℂ) (hz : z ∈ U) : d ≤ z.re ∧ z ≠ 1 ∧ ‖z‖ ≤ 2*|t| ∧ 1 ≤ ‖1-z‖ := by
    rw [show U = ball c (3/2-d) from rfl, mem_ball, dist_eq_norm] at hz
    have h := abs_re_le_norm (z-c)
    have i := abs_im_le_norm (z-c)
    have j := abs_im_le_norm (1-z)
    have k := norm_add_le (((3/2:ℝ):ℂ)) (I * (t:ℂ))
    norm_num [c,stripPoint,norm_mul] at h i j k hz
    have l : 1 ≤ ‖1-z‖ := by linarith [abs_sub_abs_le_abs_sub t z.im, abs_sub_comm t z.im]
    refine ⟨by linarith [neg_le_abs (z.re-3/2)], ?_, ?_, l⟩
    · rintro rfl
      norm_num at l
    · have kc : ‖c‖ ≤ 3/2 + |t| := by simpa [c,stripPoint] using k
      have lz := norm_le_norm_sub_add z c
      norm_num [c,stripPoint] at lz
      linarith
  have dh : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta (info z hz).2.1).differentiableWithinAt
  have bound (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖E n z‖ ≤ 2*|t| * w d n :=
    (eb hd n (info z hz).1 (info z hz).2.1).trans
      (mul_le_mul_of_nonneg_right (info z hz).2.2.1 (by unfold w; positivity))
  have D := differentiableOn_tsum_of_summable_norm (U := U) (F := E)
    ((sw hd).mul_left (2*|t|)) (by
      intro n z hz
      have dc {x : ℝ} (hx : 0 < x) {g : ℂ → ℂ} (h : DifferentiableAt ℂ g z) :
          DifferentiableAt ℂ (fun u => (x : ℂ) ^ g u) z :=
        h.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
      have hp (x : ℝ) (hx : 0 < x) : DifferentiableAt ℂ (fun u => P u x) z :=
        (dc hx (by fun_prop)).div (by fun_prop) (sub_ne_zero.mpr (info z hz).2.1.symm)
      exact ((dc (by positivity : 0 < (n:ℝ)+1) differentiableAt_id.neg).sub
        ((hp _ (by positivity)).sub (hp _ (by positivity)))).differentiableWithinAt)
    isOpen_ball bound
  have A : DifferentiableOn ℂ H U := by
    unfold H
    simp only [P, ofReal_one, one_cpow]
    exact D.sub (fun z hz => ((differentiableWithinAt_const _).div (by fun_prop)
      (sub_ne_zero.mpr (info z hz).2.1.symm)))
  refine ⟨dh.analyticOnNhd isOpen_ball, fun z hz => ?_⟩
  have e : H z = riemannZeta z := by
    apply (A.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (dh.analyticOnNhd isOpen_ball) (convex_ball c _).isPreconnected
      (mem_ball_self (by linarith : 0 < 3/2-d)) _ hz
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
      (show 1 < c.re by norm_num [c,stripPoint]))] with u hu using heq hu
  rw [← e,H,add_mul,one_mul,mul_right_comm]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [← tsum_mul_left]
    have b := fun n => bound n z hz
    have su := (sw hd).mul_left (2*|t|)
    have sn := (su.of_norm_bounded b).norm
    exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum b su)
  · simp only [P, ofReal_one, one_cpow, norm_div, norm_one]
    exact (div_le_self zero_le_one (info z hz).2.2.2).trans (by linarith)

open scoped Classical

def Q (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) := ∏ a ∈ Z, (z-a)^m a

lemma qa (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : AnalyticAt ℂ (Q Z m) z := by
  unfold Q
  fun_prop

lemma qn {Z : Finset ℂ} (m : ℂ → ℕ) {z : ℂ} (hz : z ∉ Z) : Q Z m z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (by grind))

lemma factor {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (ht : ∀ a ∈ U, analyticOrderAt f a ≠ ⊤) (Z : Finset ℂ)
    (hZ : ∀ a ∈ Z, a ∈ U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ a ∈ Z, g a ≠ 0) ∧
      ∀ z ∈ U, f z = Q Z (analyticOrderNatAt f) z * g z := by
  let m := analyticOrderNatAt f
  induction Z using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp, by simp [Q]⟩
  | @insert a Z ha ih =>
    obtain ⟨g,hg,gn,e⟩ := ih (fun b hb => hZ b (by simp [hb]))
    have au := hZ a (by simp)
    obtain ⟨h,hh,hn,he⟩ := ((hf a au).analyticOrderNatAt_eq_iff (ht a au)).mp rfl
    let p := Q Z m
    have pn := qn m ha
    let G := fun z => if z = a then h a / p a else g z / (z-a)^m a
    have eq : ∀ᶠ z in 𝓝 a, h z = p z * G z := by
      filter_upwards [he, ho.mem_nhds au, (qa Z m a).continuousAt.eventually_ne pn] with z hz zu zp
      by_cases za : z = a
      · subst z
        simp [G,mul_div_cancel₀ _ (show p a ≠ 0 from pn)]
      have l : p z * g z = (z-a)^m a * h z := (e z zu).symm.trans hz
      simp only [G, if_neg za, ← mul_div_assoc, l, mul_div_cancel_left₀ _
        (pow_ne_zero (m a) (sub_ne_zero.mpr za))]
    refine ⟨G, ?_, ?_, ?_⟩
    · intro z zu
      by_cases za : z = a
      · subst z
        apply (hh.div (qa Z m a) pn).congr
        filter_upwards [eq, (qa Z m a).continuousAt.eventually_ne pn] with z hz zp
        exact (div_eq_iff zp).mpr (hz.trans (mul_comm _ _))
      · apply ((hg z zu).div (show AnalyticAt ℂ (fun u => (u-a)^m a) z by fun_prop)
          (pow_ne_zero _ (sub_ne_zero.mpr za))).congr
        filter_upwards [eventually_ne_nhds za] with u hu
        simp [G,hu]
    · intro z hz
      by_cases za : z = a
      · subst z
        simpa [G] using div_ne_zero hn (show p a ≠ 0 from pn)
      · simp only [G, if_neg za]
        exact div_ne_zero (gn z (by simpa [za] using hz)) (pow_ne_zero _ (sub_ne_zero.mpr za))
    · intro z zu
      rw [Q, Finset.prod_insert ha]
      by_cases za : z = a
      · subst z
        change f a = (a-a)^m a * Q Z m a * G a
        rw [mul_assoc, ← show h a = Q Z m a * G a from eq.self_of_nhds]
        exact he.self_of_nhds
      · rw [e z zu]
        change p z * g z = (z-a)^m a * p z * G z
        simp only [G, if_neg za]
        have nz := pow_ne_zero (m a) (sub_ne_zero.mpr za)
        field_simp

lemma ld {c : ℂ} {r M δ : ℝ} (hr : 0 < r) (hm : 0 < M) (hd : 0 < δ)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball c r))
    (gn : ∀ z ∈ ball c r, g z ≠ 0)
    (gb : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp M * ‖g c‖)
    {s : ℂ} (hs : dist s c ≤ r - 2*δ) :
    ‖logDeriv g s‖ ≤ (2*r/δ/δ)*M := by
  have hc := mem_ball_self (x := c) hr
  have D : DifferentiableOn ℂ (logDeriv g) (ball c r) := by
    intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (gn z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F,Fc,Fd⟩ := D.isExactOn_ball.with_val_at c 0
  have dr : DifferentiableOn ℂ F (ball c r) :=
    fun z hz => (Fd z hz).differentiableAt.differentiableWithinAt
  have d (z : ℂ) (hz : z ∈ ball c r) :
      HasDerivAt (fun u => g u / exp (F u)) 0 z := by
    convert ((hg z hz).differentiableAt.hasDerivAt.div (Fd z hz).cexp (exp_ne_zero _)) using 1 <;> try rfl
    simp only [logDeriv, Pi.div_apply]
    have := gn z hz
    field_simp
    ring
  have b (z : ℂ) (hz : z ∈ ball c r) : (F z).re ≤ M := by
    have e := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (d z hz).deriv) hz hc
    rw [Fc,exp_zero,div_one,div_eq_iff (exp_ne_zero _)] at e
    have h := gb z hz
    rw [e,norm_mul,norm_exp,mul_comm] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h (norm_pos_iff.mpr (gn c hc)))
  have shift (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : z+c ∈ ball c r := by
    simpa [mem_ball,dist_eq_norm] using hz
  have sub : closedBall s δ ⊆ ball c r := fun z hz =>
    mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z s c])
  rw [← (Fd s (sub (mem_closedBall_self hd.le))).deriv]
  apply (norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2*M*r/δ) hd
    (dr.diffContOnCl_ball sub) ?_).trans (by apply le_of_eq; ring)
  intro z hz
  have h : ‖z-c‖ ≤ r-δ := by
    rw [← dist_eq_norm]
    linarith [mem_sphere.mp hz,dist_triangle z s c]
  have bc := borelCaratheodory_zero (f := fun u => F (u+c)) hm
    (dr.comp (by fun_prop) shift) (fun u hu => b _ (shift u hu)) hr
    (show z-c ∈ ball (0:ℂ) r by rw [mem_ball,dist_zero_right]; linarith) (by simpa using Fc)
  rw [sub_add_cancel] at bc
  exact bc.trans (div_le_div₀ (by positivity) (by gcongr; linarith) hd (by linarith))

open scoped ComplexConjugate

lemma maximum {c : ℂ} {R A : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (dg : DifferentiableOn ℂ g (closedBall c R)) (b : ∀ z ∈ sphere c R, ‖g z‖ ≤ A)
    {z : ℂ} (hz : z ∈ closedBall c R) : ‖g z‖ ≤ A := by
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (dg.diffContOnCl_ball (Subset.refl _)) _ (by rwa [closure_ball c hR.ne'])
  rwa [frontier_ball c hR.ne']

lemma bounds {c : ℂ} {r R A : ℝ} (hr : 0 < r) (hR : r < R)
    {g : ℂ → ℂ} (dg : DifferentiableOn ℂ g (closedBall c R))
    (Z : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ a ∈ Z, dist a c ≤ r)
    (b : ∀ z ∈ sphere c R, ‖Q Z m z * g z‖ ≤ A) :
    let N := ∑ a ∈ Z, m a
    R^N * ‖g c‖ ≤ A ∧ ∀ z ∈ ball c r, (R-r)^N * ‖g z‖ ≤ A := by
  intro N
  have hp := hr.trans hR
  let L := fun (a z : ℂ) => ((R:ℂ)^2 - conj (a-c)*(z-c))/R
  have e (z : ℂ) (h : z ∈ sphere c R) (a : ℂ) : ‖L a z‖ = ‖z-a‖ := by
    have ze : ‖z-c‖ = R := by rwa [← dist_eq_norm, ← mem_sphere]
    have eq : (R:ℂ)^2 = conj (z-c)*(z-c) := by
      rw [mul_comm (conj _),Complex.mul_conj, normSq_eq_norm_sq,ze,ofReal_pow]
    unfold L
    rw [eq, ← sub_mul, ← map_sub, sub_sub_sub_cancel_right, norm_div, norm_mul,
      norm_conj,ze,norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_div_cancel_right₀ _ hp.ne']
  constructor
  · let F := fun z => (∏ a ∈ Z, (L a z)^m a) * g z
    have df : DifferentiableOn ℂ F (closedBall c R) := by
      unfold F L
      fun_prop
    have h := maximum hp df (A := A) (by
      intro z h
      simpa only [F,Q,norm_mul,norm_prod,norm_pow,e z h] using b z h)
      (mem_closedBall_self hp.le)
    have lc (a : ℂ) : L a c = R := by
      simp [L,pow_two,show (R:ℂ) ≠ 0 by exact_mod_cast hp.ne']
    simpa only [F,norm_mul,norm_prod,norm_pow,lc,norm_real,Real.norm_eq_abs,
      abs_of_pos hp,N,Finset.prod_pow_eq_pow_sum] using h
  · intro z h
    let D := (R-r)^N
    have dp : 0 < D := pow_pos (sub_pos.mpr hR) _
    apply (le_div_iff₀' dp).mp
    refine maximum hp dg ?_ (closedBall_subset_closedBall hR.le (ball_subset_closedBall h))
    intro u hu
    apply (le_div_iff₀' dp).mpr
    have l := b u hu
    rw [norm_mul,Q,norm_prod] at l
    apply le_trans _ l
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold D N
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun a _ => pow_nonneg (sub_nonneg.mpr hR.le) _)
    intro a ha
    rw [norm_pow,← dist_eq_norm]
    exact pow_le_pow_left₀ (by linarith) (by linarith [hz a ha,mem_sphere.mp hu,dist_triangle u a c]) _

lemma scalar {A B r R : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < r) (hR : r < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T G Y : ℝ) (N : ℕ), 3 ≤ T → 0 < G → 0 < Y →
      1 ≤ r^N * G * B → R^N * G ≤ A*T → (R-r)^N * Y ≤ A*T →
      Y ≤ Real.exp (K * Real.log T) * G := by
  have hp := hr.trans hR
  have hd := sub_pos.mpr hR
  have hl := sub_pos.mpr (Real.log_lt_log hr hR)
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  let k := |Real.log r - Real.log (R-r)| / (Real.log R - Real.log r)
  let u := |Real.log A + Real.log B| / Real.log 3
  have kp : 0 ≤ k := by unfold k; positivity
  have up : 0 ≤ u := by unfold u; positivity
  refine ⟨(1+k)*(1+u), by positivity, fun T G Y N ht hg hy h1 h2 h4 => ?_⟩
  have tp : 0 < T := by linarith
  have b1 := Real.log_nonneg h1
  have b2 := Real.log_le_log (by positivity) h2
  have b4 := Real.log_le_log (by positivity) h4
  rw [Real.log_mul (by positivity) hb.ne', Real.log_mul (by positivity) hg.ne', Real.log_pow] at b1
  rw [Real.log_mul (by positivity) hg.ne', Real.log_pow, Real.log_mul ha.ne' tp.ne'] at b2
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow, Real.log_mul ha.ne' tp.ne'] at b4
  have ku : Real.log A + Real.log B ≤ u * Real.log T := calc
    _ ≤ u * Real.log 3 := by unfold u; rw [div_mul_cancel₀ _ h3.ne']; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ht) up
  have kn : Real.log r - Real.log (R-r) ≤ k * (Real.log R - Real.log r) := by
    unfold k
    rw [div_mul_cancel₀ _ hl.ne']
    exact le_abs_self _
  have n : (N:ℝ) * (Real.log R - Real.log r) ≤ (1+u) * Real.log T := by linarith
  apply (Real.log_le_log_iff hy (by positivity)).mp
  rw [Real.log_mul (by positivity) hg.ne',Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left kn (Nat.cast_nonneg (α := ℝ) N),mul_le_mul_of_nonneg_left n kp]

lemma splitLD {f g : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ}
    (e : f =ᶠ[𝓝 s] fun z => Q Z m z * g z)
    (hs : s ∉ Z) (gn : g s ≠ 0) (dg : DifferentiableAt ℂ g s) :
    logDeriv f s = (∑ a ∈ Z, (m a : ℂ) / (s-a)) + logDeriv g s := by
  have eq : logDeriv f s = logDeriv (fun z => Q Z m z * g z) s := by
    simp only [logDeriv_apply,e.deriv_eq,e.eq_of_nhds]
  rw [eq, logDeriv_mul s (qn m hs) gn (qa Z m s).differentiableAt dg]
  congr 1
  unfold Q
  rw [logDeriv_prod (f := fun a z => (z-a)^m a)
    (fun a ha => pow_ne_zero _ (sub_ne_zero.mpr (by grind))) (by intros; fun_prop)]
  apply Finset.sum_congr rfl
  intro a _
  rw [logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337774.main := by
  intro σ hσ hσ'
  let d := σ/4
  let r := 3/2 - 3*σ/4
  let R := 3/2 - σ/2
  let δ := σ/8
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1 := by unfold d; linarith
  have hr : 0 < r := by unfold r; linarith
  have hR : r < R := by unfold r R; linarith
  have hU : R < 3/2-d := by unfold R d; linarith
  have hp : 0 < δ := by unfold δ; linarith
  let A := 2 * (∑' n, w d n) + 1
  have ha : 0 < A := by unfold A w; positivity
  obtain ⟨B,hb,low⟩ := OMA_Helpers.lower
  obtain ⟨K,hk,sc⟩ := scalar ha hb hr hR
  have h3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨2*r/δ/δ*K + 1/Real.log 3, by positivity, fun t ht => ?_⟩
  let c := stripPoint (3/2) t
  let U := ball c (3/2-d)
  have hc : c ∈ U := mem_ball_self (by linarith)
  have sub : closedBall c R ⊆ U := closedBall_subset_ball hU
  have subr : ball c r ⊆ U := ball_subset_ball (hR.trans hU).le
  obtain ⟨hf,b⟩ := OMA_Helpers.upper hd hd' ht
  have lc := low c (by norm_num [c,stripPoint])
  have cn : riemannZeta c ≠ 0 := by
    intro e
    rw [e,norm_zero,zero_mul] at lc
    linarith
  have nt (z : ℂ) (hz : z ∈ U) : analyticOrderAt riemannZeta z ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c _).isPreconnected hc hz
      (fun e => cn (analyticOrderAt_eq_top.mp e).self_of_nhds)
  let Z := (isCompact_closedBall c r).inter_riemannZetaZeros_finite.toFinset
  have ze (z : ℂ) : z ∈ Z ↔ riemannZeta z = 0 ∧ dist z c ≤ r := by
    simp [Z,riemannZetaZeros, and_comm]
  refine ⟨Z, fun z => by rw [ze,dist_eq_norm], ?_⟩
  have zr (a : ℂ) (h : a ∈ Z) := ((ze a).mp h).2
  obtain ⟨g,hg,ng,eq⟩ := factor (U := U) isOpen_ball hf nt Z
    (fun a h => mem_ball.mpr ((zr a h).trans_lt (hR.trans hU)))
  have gn (z : ℂ) (hz : z ∈ ball c r) : g z ≠ 0 := by
    intro e
    apply ng z ((ze z).mpr ⟨?_, (mem_ball.mp hz).le⟩) e
    rw [eq z (subr hz),e,mul_zero]
  let m := analyticOrderNatAt riemannZeta
  let N := ∑ a ∈ Z, m a
  obtain ⟨bc,byz⟩ := bounds hr hR (hg.differentiableOn.mono sub) Z m zr
    (A := A*|t|) (fun z hz => by
      have zu := sub (sphere_subset_closedBall hz)
      exact (congrArg norm (eq z zu)).symm.le.trans (b z zu))
  have lc' : 1 ≤ r^N * ‖g c‖ * B := by
    rw [eq c hc,norm_mul] at lc
    apply lc.trans
    apply mul_le_mul_of_nonneg_right _ hb.le
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold Q N
    rw [norm_prod,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro a ha'
    rw [norm_pow,← dist_eq_norm,dist_comm]
    exact pow_le_pow_left₀ dist_nonneg (zr a ha') _
  have gb (z : ℂ) (hz : z ∈ ball c r) : ‖g z‖ ≤ Real.exp (K * Real.log |t|) * ‖g c‖ :=
    sc _ _ _ N ht (norm_pos_iff.mpr (gn c (mem_ball_self hr))) (norm_pos_iff.mpr (gn z hz))
      lc' bc (byz z hz)
  intro x hx hx' hn
  let s := stripPoint x t
  have hs : dist s c ≤ r - 2*δ := by
    simp only [s,c,stripPoint,dist_eq_norm,add_sub_add_right_eq_sub,← ofReal_sub,
      norm_real, Real.norm_eq_abs]
    unfold r δ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sb : s ∈ ball c r := mem_ball.mpr (by linarith)
  have su := subr sb
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 3) ht
  have ld' := ld hr (mul_pos hk (h3.trans_le hlog)) hp (hg.mono subr) gn gb hs
  have es : riemannZeta =ᶠ[𝓝 s] fun z => Q Z m z * g z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds su) eq
  have sl := splitLD es (fun h => hn ((ze s).mp h).1) (gn s sb) (hg s su).differentiableAt
  have po : ‖1 / (s-1)‖ ≤ 1 / Real.log 3 * Real.log |t| := by
    have h := abs_im_le_norm (s-1)
    simp [s,stripPoint] at h
    rw [norm_div,norm_one]
    exact (div_le_self zero_le_one (by unfold s stripPoint; linarith : 1 ≤ ‖s-1‖)).trans
      (by rw [one_div, le_inv_mul_iff₀ h3]; simpa using hlog)
  change ‖logDeriv riemannZeta s + 1/(s-1) - ∑ a ∈ Z, (m a : ℂ)/(s-a)‖ ≤ _
  rw [sl,add_assoc,add_sub_cancel_left,add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add ld' po)
