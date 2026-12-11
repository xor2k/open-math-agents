import OMAStatements.S_mo_200375

open Filter Topology MeasureTheory Set intervalIntegral

namespace OMA.Laplace

private theorem continuous_int {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    {f : X → ℝ → ℝ} {b : X → ℝ}
    (hf : Continuous (Function.uncurry f)) (hb : Continuous b) :
    Continuous (fun p => ∫ t in (0 : ℝ)..b p, f p t) := by
  have hc : Continuous (Function.uncurry (fun p (t : ℝ) => f p (b p * t))) := by
    exact hf.comp (continuous_fst.prodMk ((hb.comp continuous_fst).mul continuous_snd))
  have hd : Continuous (fun p => ∫ t in (0 : ℝ)..1, f p (b p * t)) := by
    simp only [integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hc isCompact_Icc
  convert hb.mul hd using 1
  ext p
  change (∫ t in (0 : ℝ)..b p, f p t) = b p * ∫ t in (0 : ℝ)..1, f p (b p * t)
  simpa only [mul_zero, mul_one] using
    (mul_integral_comp_mul_left (a := 0) (b := 1) (f := f p) (b p)).symm

private noncomputable def F (a u d : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..d, Real.exp (-a * u * v)

private noncomputable def J (a b d : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..b, F a u d

private theorem contF (a : ℝ) : Continuous (fun p : ℝ × ℝ => F a p.1 p.2) := by
  apply continuous_int _ continuous_snd
  change Continuous (fun p : (ℝ × ℝ) × ℝ => Real.exp (-a * p.1.1 * p.2))
  fun_prop

private theorem contJ (a : ℝ) : Continuous (fun p : ℝ × ℝ => J a p.1 p.2) := by
  apply continuous_int _ continuous_fst
  exact (contF a).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))

private theorem F_nonneg (a u : ℝ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ F a u d :=
  integral_nonneg hd fun _ _ => (Real.exp_pos _).le

private theorem J_nonneg (a : ℝ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ J a b d :=
  integral_nonneg hb fun u _ => F_nonneg a u hd

private theorem integral_upper_mono {f : ℝ → ℝ} (hf : Continuous f)
    {b d : ℝ} (hbd : b ≤ d) (hn : ∀ x ∈ Icc b d, 0 ≤ f x) :
    (∫ x in (0 : ℝ)..b, f x) ≤ ∫ x in (0 : ℝ)..d, f x := by
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 b)
    (hf.intervalIntegrable b d)]
  exact le_add_of_nonneg_right (integral_nonneg hbd hn)

private theorem J_mono (a : ℝ) {b d B D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hB : b ≤ B) (hD : d ≤ D) : J a b d ≤ J a B D := by
  have hcont (z : ℝ) : Continuous (fun u => F a u z) :=
    (contF a).comp (continuous_id.prodMk continuous_const)
  calc
    J a b d ≤ J a b D := by
      apply integral_mono_on hb ((hcont d).intervalIntegrable _ _)
        ((hcont D).intervalIntegrable _ _)
      intro u _
      exact integral_upper_mono (by fun_prop) hD (fun _ _ => (Real.exp_pos _).le)
    _ ≤ J a B D :=
      integral_upper_mono (hcont D) hB (fun u _ => F_nonneg a u (hd.trans hD))

private theorem shift (b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..1, f (x - b)) = ∫ x in (0 : ℝ)..1-b, f x := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    (integral_comp_add_right (a := b) (b := 1) f (-b))

private theorem I_eq (a : ℝ) : OMA.S_mo_200375.I a =
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, J a (1-x) (1-y) := by
  unfold OMA.S_mo_200375.I
  apply integral_congr
  intro x _
  apply integral_congr
  intro y _
  change (∫ z in x..1, ∫ w in y..1, Real.exp (-a * (z-x) * (w-y))) =
    ∫ u in (0 : ℝ)..1-x, F a u (1-y)
  rw [← shift x (fun u => F a u (1-y))]
  apply integral_congr
  intro z _
  exact shift y (fun v => Real.exp (-a * (z-x) * v))

private theorem cont_outer (a : ℝ) (b : ℝ) :
    Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..b, J a (1-x) (1-y)) := by
  apply continuous_int _ continuous_const
  exact (contJ a).comp ((continuous_const.sub continuous_fst).prodMk
    (continuous_const.sub continuous_snd))

private theorem I_upper (a : ℝ) : OMA.S_mo_200375.I a ≤ J a 1 1 := by
  rw [I_eq]
  have hi : (∫ _ : ℝ in (0 : ℝ)..1, J a 1 1) = J a 1 1 := by simp
  conv_rhs => rw [← hi]
  apply integral_mono_on zero_le_one ((cont_outer a 1).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  intro x hx
  conv_rhs => rw [← hi]
  apply integral_mono_on zero_le_one
    (((contJ a).comp (continuous_const.prodMk (continuous_const.sub continuous_id))).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  intro y hy
  exact J_mono a (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
    (sub_le_self _ hx.1) (sub_le_self _ hy.1)

private theorem I_lower (a : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    (1-c)^2 * J a c c ≤ OMA.S_mo_200375.I a := by
  let b := 1-c
  have hb : 0 ≤ b := sub_nonneg.mpr hc₁
  have hb₁ : b ≤ 1 := sub_le_self _ hc
  rw [I_eq]
  calc
    (1-c)^2 * J a c c =
        ∫ _ : ℝ in (0 : ℝ)..b, b * J a c c := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, b]
      ring
    _ ≤ ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..1, J a (1-x) (1-y) := by
      apply integral_mono_on hb (continuous_const.intervalIntegrable _ _)
        ((cont_outer a 1).intervalIntegrable _ _)
      intro x hx
      have hxb : c ≤ 1-x := by
        have hx' : x ≤ b := hx.2
        dsimp [b] at hx'
        linarith
      have hcont : Continuous (fun y : ℝ => J a (1-x) (1-y)) :=
        (contJ a).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      change b * J a c c ≤ ∫ y in (0 : ℝ)..1, J a (1-x) (1-y)
      calc
        b * J a c c = ∫ _ : ℝ in (0 : ℝ)..b, J a c c := by simp [smul_eq_mul]
        _ ≤ ∫ y in (0 : ℝ)..b, J a (1-x) (1-y) := by
          apply integral_mono_on hb (continuous_const.intervalIntegrable _ _)
            (hcont.intervalIntegrable _ _)
          intro y hy
          exact J_mono a hc hc hxb (by
            have hy' : y ≤ b := hy.2
            dsimp [b] at hy'
            linarith)
        _ ≤ ∫ y in (0 : ℝ)..1, J a (1-x) (1-y) :=
          integral_upper_mono hcont hb₁ fun y hy =>
            J_nonneg a (hc.trans hxb) (sub_nonneg.mpr hy.2)
    _ ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, J a (1-x) (1-y) :=
      integral_upper_mono (cont_outer a 1) hb₁ fun x hx =>
        integral_nonneg zero_le_one fun y hy =>
          J_nonneg a (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)

private noncomputable def H (t : ℝ) : ℝ := F 1 t 1

private theorem contH : Continuous H :=
  (contF 1).comp (continuous_id.prodMk continuous_const)

private theorem scale (a c : ℝ) :
    a * J a c c = ∫ t in (0 : ℝ)..a*c*c, H t := by
  have he (u : ℝ) : F a u c = c * H (a*c*u) := by
    unfold F H
    have hs := mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun v => Real.exp (-a*u*v)) c
    simp only [mul_zero, mul_one] at hs
    rw [← hs]
    congr 1
    apply integral_congr
    intro v _
    dsimp
    congr 1
    ring
  simp only [J, he, intervalIntegral.integral_const_mul, ← mul_assoc]
  simpa only [mul_zero] using
    (mul_integral_comp_mul_left (a := 0) (b := c) (f := H) (a*c))

private theorem H_formula {t : ℝ} (ht : 0 < t) :
    H t = (1 - Real.exp (-t)) / t := by
  have h := mul_integral_comp_mul_left (a := 0) (b := 1) (f := Real.exp) (-t)
  simp only [mul_zero, mul_one, integral_exp, Real.exp_zero] at h
  change (∫ v in (0 : ℝ)..1, Real.exp (-(1:ℝ) * t * v)) = _
  rw [show -(1:ℝ) * t = -t by ring]
  apply (eq_div_iff ht.ne').2
  linarith only [h]

private theorem H_head : (∫ t in (0 : ℝ)..1, H t) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact integral_nonneg zero_le_one fun t _ => F_nonneg 1 t zero_le_one
  · calc
      (∫ t in (0 : ℝ)..1, H t) ≤ ∫ _ : ℝ in (0 : ℝ)..1, (1:ℝ) := by
        apply integral_mono_on zero_le_one (contH.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro t ht
        change F 1 t 1 ≤ 1
        unfold F
        calc
          (∫ v in (0 : ℝ)..1, Real.exp (-(1:ℝ)*t*v)) ≤
              ∫ _ : ℝ in (0 : ℝ)..1, (1:ℝ) := by
            apply integral_mono_on zero_le_one
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (continuous_const.intervalIntegrable _ _)
            intro v hv
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.1) hv.1)
          _ = 1 := by simp
      _ = 1 := by simp

private theorem H_tail {T : ℝ} (hT : 1 ≤ T) :
    Real.log T - 1 ≤ (∫ t in (1 : ℝ)..T, H t) ∧
      (∫ t in (1 : ℝ)..T, H t) ≤ Real.log T := by
  have hp : 0 < T := zero_lt_one.trans_le hT
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuous_id.continuousOn.inv₀ (fun t ht =>
      (zero_lt_one.trans_le (show 1 ≤ t from ht.1)).ne')
  have hexp : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have he : (∫ t in (1 : ℝ)..T, Real.exp (-t)) ≤ 1 := by
    have h := mul_integral_comp_mul_left (a := 1) (b := T) (f := Real.exp) (-1)
    simp only [mul_one, neg_one_mul, integral_exp] at h
    linarith [(Real.exp_pos (-T)).le, Real.exp_le_one_iff.mpr (show -(1:ℝ) ≤ 0 by norm_num)]
  have hi : (∫ t in (1 : ℝ)..T, t⁻¹) = Real.log T := by
    simpa only [div_one] using integral_inv_of_pos zero_lt_one hp
  constructor
  · have hm := integral_mono_on hT (hinv.sub (hexp.intervalIntegrable _ _))
        (contH.intervalIntegrable 1 T) (fun t ht => by
          have ht₁ : 1 ≤ t := ht.1
          have ht₀ := zero_lt_one.trans_le ht₁
          change t⁻¹ - Real.exp (-t) ≤ H t
          rw [H_formula ht₀]
          apply (le_div_iff₀ ht₀).2
          rw [sub_mul, inv_mul_cancel₀ ht₀.ne']
          nlinarith [mul_le_mul_of_nonneg_left ht₁ (Real.exp_pos (-t)).le])
    rw [integral_sub hinv (hexp.intervalIntegrable _ _), hi] at hm
    linarith
  · rw [← hi]
    apply integral_mono_on hT (contH.intervalIntegrable _ _) hinv
    intro t ht
    have ht₀ := zero_lt_one.trans_le ht.1
    rw [H_formula ht₀, div_le_iff₀ ht₀, inv_mul_cancel₀ ht₀.ne']
    linarith [(Real.exp_pos (-t)).le]

private theorem H_estimate {T : ℝ} (hT : 1 ≤ T) :
    Real.log T - 1 ≤ (∫ t in (0 : ℝ)..T, H t) ∧
      (∫ t in (0 : ℝ)..T, H t) ≤ Real.log T + 1 := by
  rw [← integral_add_adjacent_intervals (contH.intervalIntegrable 0 1)
    (contH.intervalIntegrable 1 T)]
  obtain ⟨hl, hu⟩ := H_tail hT
  exact ⟨by linarith [H_head.1], by linarith [H_head.2]⟩

private theorem rect_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a => J a c c / (Real.log a / a)) atTop (𝓝 1) := by
  let k := Real.log c + Real.log c
  have bound (d : ℝ) :
      Tendsto (fun a : ℝ => 1 + d / Real.log a) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := d)).div_atTop Real.tendsto_log_atTop)
  have he : ∀ᶠ a : ℝ in atTop,
      1 + (k-1) / Real.log a ≤ J a c c / (Real.log a / a) ∧
        J a c c / (Real.log a / a) ≤ 1 + (k+1) / Real.log a := by
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (1 / (c*c))] with a ha hb
    have ha₀ : 0 < a := zero_lt_one.trans ha
    have hl := Real.log_pos ha
    have hT : 1 ≤ a*c*c := by
      simpa only [mul_assoc] using (div_le_iff₀ (mul_pos hc hc)).1 hb
    obtain ⟨hlow, hupp⟩ := H_estimate hT
    rw [← scale a c, Real.log_mul (mul_ne_zero ha₀.ne' hc.ne') hc.ne',
      Real.log_mul ha₀.ne' hc.ne'] at hlow hupp
    rw [div_div_eq_mul_div, mul_comm (J a c c)]
    constructor
    · apply (le_div_iff₀ hl).2
      have hh : (1 + (k-1) / Real.log a) * Real.log a = Real.log a + (k-1) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
      rw [hh]
      dsimp [k]
      linarith
    · apply (div_le_iff₀ hl).2
      have hh : (1 + (k+1) / Real.log a) * Real.log a = Real.log a + (k+1) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
      rw [hh]
      dsimp [k]
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound (k-1)) (bound (k+1))
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

private theorem limit_I :
    Tendsto (fun a => OMA.S_mo_200375.I a / (Real.log a / a)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let c := min (1/2 : ℝ) ((1-l)/4)
    have hc : 0 < c := lt_min (by norm_num) (by linarith)
    have hc₁ : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hc' : c ≤ (1-l)/4 := min_le_right _ _
    have hlc : l < (1-c)^2 := by nlinarith [sq_nonneg c]
    have hlim : Tendsto (fun a => (1-c)^2 * (J a c c / (Real.log a / a)))
        atTop (𝓝 ((1-c)^2)) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := (1-c)^2)).mul (rect_limit hc)
    filter_upwards [(tendsto_order.1 hlim).1 l hlc, eventually_gt_atTop (1:ℝ)] with a hla ha
    have hd := div_nonneg (Real.log_pos ha).le (zero_lt_one.trans ha).le
    exact hla.trans_le (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (I_lower a hc.le hc₁) hd)
  · intro u hu
    filter_upwards [(tendsto_order.1 (rect_limit (c := 1) zero_lt_one)).2 u hu,
      eventually_gt_atTop (1:ℝ)] with a hua ha
    have hd := div_nonneg (Real.log_pos ha).le (zero_lt_one.trans ha).le
    exact (div_le_div_of_nonneg_right (I_upper a) hd).trans_lt hua

end OMA.Laplace

theorem OMA.solution : type_of% @OMA.S_mo_200375.main :=
  OMA.Laplace.limit_I
