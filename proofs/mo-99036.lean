import OMAStatements.S_mo_99036

namespace OMA.P_mo_99036

open Real Set MeasureTheory Filter
open scoped Topology

private noncomputable def profile (x : ℝ) : ℝ :=
  (√(1 + x ^ 2))⁻¹

private lemma continuous_profile : Continuous profile := by
  unfold profile
  exact (continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
    (fun x => (sqrt_pos.2 (by dsimp; positivity)).ne')

private lemma hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have h : HasDerivAt (fun y : ℝ => √(1 + y ^ 2)) _ x :=
    (((hasDerivAt_id x).pow 2).const_add 1).sqrt hx.ne'
  convert h using 1
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
  field_simp

private lemma hasDerivAt_profile (x : ℝ) :
    HasDerivAt profile (-x / (√(1 + x ^ 2)) ^ 3) x := by
  have hs : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h : HasDerivAt profile _ x := (hasDerivAt_sqrt_one_add_sq x).inv hs
  convert h using 1
  field_simp

private lemma strictConvexOn_profile : StrictConvexOn ℝ (Ici 1) profile := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ici 1) continuous_profile.continuousOn
  intro x hx
  change 1 ≤ x at hx
  have hx' : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := sqrt_pos.2 hx'
  have hd : HasDerivAt (fun y : ℝ => -y / (√(1 + y ^ 2)) ^ 3)
      ((2 * x ^ 2 - 1) / (√(1 + x ^ 2)) ^ 5) x := by
    have h : HasDerivAt (fun y : ℝ => -y / (√(1 + y ^ 2)) ^ 3) _ x :=
      (hasDerivAt_id x).neg.div ((hasDerivAt_sqrt_one_add_sq x).pow 3) (pow_ne_zero _ hs.ne')
    convert h using 1
    simp only [id_eq, Pi.neg_apply, Nat.reduceSub, Nat.cast_ofNat]
    field_simp
    rw [sq_sqrt hx'.le]
    ring
  change 0 < deriv (deriv profile) x
  rw [show deriv profile = _ from funext (fun y => (hasDerivAt_profile y).deriv), hd.deriv]
  exact div_pos (by nlinarith [sq_nonneg (x - 1)]) (pow_pos hs _)

private lemma profile_pair (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    profile 2 + profile 2 < profile (2 - t) + profile (2 + t) := by
  have ha : 2 - t ∈ Ici (1 : ℝ) := mem_Ici.2 (by linarith [ht.2])
  have hb : 2 + t ∈ Ici (1 : ℝ) := mem_Ici.2 (by linarith [ht.1])
  have hab : 2 - t ≠ 2 + t := fun h => ht0 (by linarith)
  have h := strictConvexOn_profile.2 ha hb hab
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 : ℝ) / 2 * (2 - t) + (1 : ℝ) / 2 * (2 + t) = 2 by ring] at h
  linarith

private lemma integral_profile_lt :
    (∫ _t in (-1 : ℝ)..1, profile 2) < ∫ t in (-1 : ℝ)..1, profile (2 - t) := by
  have hc : Continuous (fun _t : ℝ => profile 2) := continuous_const
  have hm : Continuous (fun t : ℝ => profile (2 - t)) :=
    continuous_profile.comp (by fun_prop)
  have hp : Continuous (fun t : ℝ => profile (2 + t)) :=
    continuous_profile.comp (by fun_prop)
  have hpair := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := -1) (b := 1) (by norm_num)
    (hc.add hc).continuousOn (hm.add hp).continuousOn
    (fun t ht => by
      by_cases h : t = 0
      · simp [h]
      · exact (profile_pair t (Ioc_subset_Icc_self ht) h).le)
    ⟨1, by norm_num, profile_pair 1 (by norm_num) (by norm_num)⟩
  have hreflect : (∫ t in (-1 : ℝ)..1, profile (2 + t)) =
      ∫ t in (-1 : ℝ)..1, profile (2 - t) := by
    simpa [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun t => profile (2 - t)))
  simp only [Pi.add_apply] at hpair
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add (hm.intervalIntegrable _ _) (hp.intervalIntegrable _ _), hreflect] at hpair
  linarith

private noncomputable def center : ℝ := arctan (1 / 2)

private lemma center_pos : 0 < center := arctan_pos.2 (by norm_num)

private lemma center_lt_pi : center < π :=
  (arctan_lt_pi_div_two _).trans (by linarith [pi_pos])

private lemma sin_center_pos : 0 < sin center := sin_pos_of_pos_of_lt_pi center_pos center_lt_pi

private lemma cot_center : cos center / sin center = 2 := by
  rw [center, cos_arctan, sin_arctan]
  have h : √(1 + (1 / 2 : ℝ) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

private noncomputable def angle (e t : ℝ) : ℝ := center + e * t

/-- For positive `e` and nonnegative `k`, the factor multiplying `1 / sin θ` is at most one
on `[center - e, center + e]`. -/
private noncomputable def radius (e k θ : ℝ) : ℝ :=
  exp (k * ((θ - center) ^ 2 / e - e) / 2) / sin θ

private lemma radius_zero (e : ℝ) : radius e 0 = fun θ => 1 / sin θ := by
  funext θ
  simp [radius]

private lemma admissible_radius {e : ℝ} (he : 0 < e) (ha : 0 < center - e)
    (hb : center + e < π) : S_mo_99036.Admissible (center - e) (center + e) 1 (radius e 1) := by
  have hs (θ : ℝ) (hθ : θ ∈ Icc (center - e) (center + e)) : 0 < sin θ :=
    sin_pos_of_pos_of_lt_pi (ha.trans_le hθ.1) (hθ.2.trans_lt hb)
  have hy (θ : ℝ) (hθ : θ ∈ Icc (center - e) (center + e)) :
      radius e 1 θ * sin θ = exp (((θ - center) ^ 2 / e - e) / 2) := by
    simp [radius, div_mul_cancel₀ _ (hs θ hθ).ne']
  refine ⟨?_, fun θ hθ => div_pos (exp_pos _) (hs θ hθ), ?_, ?_, ?_⟩
  · have hnum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun θ : ℝ => exp (1 * ((θ - center) ^ 2 / e - e) / 2)) := by
      fun_prop
    exact hnum.contDiffOn.div contDiff_sin.contDiffOn (fun θ hθ => (hs θ hθ).ne')
  · rw [hy _ ⟨le_rfl, by linarith⟩]
    rw [show center - e - center = -e by ring, neg_sq, pow_two, mul_div_cancel_right₀ _ he.ne']
    simp
  · rw [hy _ ⟨by linarith, le_rfl⟩]
    rw [show center + e - center = e by ring, pow_two, mul_div_cancel_right₀ _ he.ne']
    simp
  · intro θ hθ
    rw [hy θ hθ, ← exp_zero]
    apply exp_le_exp.mpr
    have hu : |θ - center| ≤ e := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsq : (θ - center) ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs (θ - center)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu _
    have hd : (θ - center) ^ 2 / e ≤ e := (div_le_iff₀ he).2 (by simpa [pow_two] using hsq)
    linarith

private lemma radius_deriv_div (e k θ : ℝ) (hs : sin θ ≠ 0) :
    deriv (radius e k) θ / radius e k θ = k * ((θ - center) / e) - cos θ / sin θ := by
  have hd : HasDerivAt (fun x : ℝ => k * ((x - center) ^ 2 / e - e) / 2)
      (k * ((θ - center) / e)) θ := by
    have h : HasDerivAt (fun x : ℝ => k * ((x - center) ^ 2 / e - e) / 2) _ θ :=
      ((((((hasDerivAt_id θ).sub_const center).pow 2).div_const e).sub_const e).const_mul k).div_const 2
    convert h using 1
    simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
    ring
  have h := (hd.exp.div (hasDerivAt_sin θ) hs).deriv
  change deriv (radius e k) θ = _ at h
  rw [h]
  unfold radius
  field_simp [exp_ne_zero]

/-- A positive continuous denominator which agrees with sine for angles near the center. -/
private noncomputable def safeSin (θ : ℝ) : ℝ := max (sin center / 2) (sin θ)

private lemma safeSin_pos (θ : ℝ) : 0 < safeSin θ :=
  (half_pos sin_center_pos).trans_le (le_max_left ..)

private lemma safeSin_angle {e t : ℝ} (he : 0 ≤ e) (hes : e < sin center / 2)
    (ht : t ∈ Icc (-1 : ℝ) 1) : safeSin (angle e t) = sin (angle e t) := by
  have h : |angle e t - center| ≤ e := by
    rw [show angle e t - center = e * t by unfold angle; ring, abs_mul, abs_of_nonneg he]
    exact mul_le_of_le_one_right he (abs_le.mpr ht)
  have hs := (abs_sin_sub_sin_le (angle e t) center).trans h
  exact max_eq_right (by linarith [(abs_le.mp hs).1])

/-- After rescaling, the densities have a continuous extension to interval half-length zero.
The powers zero and one give the displayed and geometric functionals respectively. -/
private noncomputable def density (p : ℕ) (k e t : ℝ) : ℝ :=
  (exp (k * e * (t ^ 2 - 1) / 2) / safeSin (angle e t)) ^ p /
    safeSin (angle e t) ^ 2 * profile (cos (angle e t) / safeSin (angle e t) - k * t)

private noncomputable def rescaledIntegral (p : ℕ) (k e : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, density p k e t

private lemma continuous_rescaledIntegral (p : ℕ) (k : ℝ) : Continuous (rescaledIntegral p k) := by
  have hθ : Continuous (fun z : ℝ × ℝ => angle z.1 z.2) := by unfold angle; fun_prop
  have hs : Continuous (fun z : ℝ × ℝ => safeSin (angle z.1 z.2)) := by
    unfold safeSin
    exact continuous_const.max (continuous_sin.comp hθ)
  have hexp : Continuous (fun z : ℝ × ℝ => exp (k * z.1 * (z.2 ^ 2 - 1) / 2)) := by fun_prop
  have hr := hexp.div hs (fun z => (safeSin_pos (angle z.1 z.2)).ne')
  have hp := (continuous_cos.comp hθ).div hs (fun z => (safeSin_pos (angle z.1 z.2)).ne')
  have hw := (hr.pow p).div (hs.pow 2) (fun z => pow_ne_zero _ (safeSin_pos (angle z.1 z.2)).ne')
  have hc : Continuous (Function.uncurry (density p k)) :=
    hw.mul (continuous_profile.comp (hp.sub (continuous_const.mul continuous_snd)))
  unfold rescaledIntegral
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

private lemma rescaledIntegral_zero (p : ℕ) (k : ℝ) :
    rescaledIntegral p k 0 =
      ((1 / sin center) ^ p / sin center ^ 2) *
        ∫ t in (-1 : ℝ)..1, profile (2 - k * t) := by
  unfold rescaledIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  have hs : safeSin center = sin center := max_eq_right (by linarith [sin_center_pos])
  simp [density, angle, hs, cot_center]

private lemma rescaledIntegral_lt_at_zero (p : ℕ) :
    rescaledIntegral p 0 0 < rescaledIntegral p 1 0 := by
  simp only [rescaledIntegral_zero, zero_mul, sub_zero, one_mul]
  exact mul_lt_mul_of_pos_left integral_profile_lt (by positivity [sin_center_pos])

/-- The limiting strict inequalities persist on some interval of positive length. -/
private lemma exists_half_length : ∃ e : ℝ, 0 < e ∧ 0 < center - e ∧ center + e < π ∧
    e < sin center / 2 ∧ rescaledIntegral 0 0 e < rescaledIntegral 0 1 e ∧
    rescaledIntegral 1 0 e < rescaledIntegral 1 1 e := by
  have hav (p : ℕ) : ∀ᶠ e in 𝓝 (0 : ℝ), rescaledIntegral p 0 e < rescaledIntegral p 1 e :=
    ((continuous_rescaledIntegral p 0).continuousAt).eventually_lt
      ((continuous_rescaledIntegral p 1).continuousAt) (rescaledIntegral_lt_at_zero p)
  have hleft : ∀ᶠ e in 𝓝 (0 : ℝ), e < center := eventually_lt_nhds center_pos
  have hright : ∀ᶠ e in 𝓝 (0 : ℝ), e < π - center :=
    eventually_lt_nhds (sub_pos.2 center_lt_pi)
  have hsin : ∀ᶠ e in 𝓝 (0 : ℝ), e < sin center / 2 :=
    eventually_lt_nhds (half_pos sin_center_pos)
  have hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ 0 < center - e ∧ center + e < π ∧
      e < sin center / 2 ∧ rescaledIntegral 0 0 e < rescaledIntegral 0 1 e ∧
      rescaledIntegral 1 0 e < rescaledIntegral 1 1 e := by
    filter_upwards [hp, hleft.filter_mono nhdsWithin_le_nhds,
      hright.filter_mono nhdsWithin_le_nhds, hsin.filter_mono nhdsWithin_le_nhds,
      (hav 0).filter_mono nhdsWithin_le_nhds, (hav 1).filter_mono nhdsWithin_le_nhds]
      with e he h₁ h₂ h₃ h₄ h₅
    exact ⟨he, sub_pos.2 h₁, by linarith, h₃, h₄, h₅⟩
  exact h.exists

private noncomputable def polarDensity (p : ℕ) (r : ℝ → ℝ) (θ : ℝ) : ℝ :=
  r θ ^ p / sin θ ^ 2 * profile (-(deriv r θ / r θ))

private lemma rescaledIntegral_eq (p : ℕ) (k : ℝ) {e : ℝ} (he : 0 < e) (hes : e < sin center / 2) :
    e * rescaledIntegral p k e = ∫ θ in (center - e)..(center + e), polarDensity p (radius e k) θ := by
  calc
    e * rescaledIntegral p k e = e * ∫ t in (-1 : ℝ)..1, polarDensity p (radius e k) (angle e t) := by
      unfold rescaledIntegral
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro t ht
      have hs := safeSin_angle he.le hes ht
      have hsin : sin (angle e t) ≠ 0 := by
        rw [← hs]
        exact (safeSin_pos _).ne'
      have harg : angle e t - center = e * t := by unfold angle; ring
      have hdiv : (angle e t - center) / e = t := by
        rw [harg, mul_comm, mul_div_cancel_right₀ _ he.ne']
      have hexp : (angle e t - center) ^ 2 / e - e = e * (t ^ 2 - 1) := by
        rw [harg]
        field_simp
      simp only [density, polarDensity, hs]
      rw [radius_deriv_div e k _ hsin, hdiv, neg_sub, radius, hexp, ← mul_assoc]
    _ = _ := by
      simpa only [angle, smul_eq_mul, mul_neg, mul_one, sub_eq_add_neg] using
        (intervalIntegral.smul_integral_comp_add_mul (a := -1) (b := 1)
          (polarDensity p (radius e k)) e center)

private lemma polarDensity_zero (r : ℝ → ℝ) (θ : ℝ) :
    polarDensity 0 r θ = 1 / (sin θ ^ 2 * √(1 + (deriv r θ / r θ) ^ 2)) := by
  simp [polarDensity, profile, div_eq_mul_inv, mul_comm]

private lemma polarDensity_one {r : ℝ → ℝ} {θ : ℝ} (hr : 0 < r θ) (hs : sin θ ≠ 0) :
    polarDensity 1 r θ = (1 / √(r θ ^ 2 + deriv r θ ^ 2)) * (r θ ^ 2 / sin θ ^ 2) := by
  have hroot :
      √(r θ ^ 2 + deriv r θ ^ 2) = r θ * √(1 + (deriv r θ / r θ) ^ 2) := by
    calc
      √(r θ ^ 2 + deriv r θ ^ 2) = √(r θ ^ 2 * (1 + (deriv r θ / r θ) ^ 2)) := by
        congr 1
        field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  have hpos : 0 < √(1 + (deriv r θ / r θ) ^ 2) := sqrt_pos.2 (by positivity)
  simp only [polarDensity, pow_one, profile, neg_sq, hroot]
  field_simp [hr.ne', hs, hpos.ne']

private lemma rescaledIntegral_eq_J {e : ℝ} (he : 0 < e) (hes : e < sin center / 2) (k : ℝ) :
    e * rescaledIntegral 0 k e = S_mo_99036.J (center - e) (center + e) (radius e k) := by
  rw [rescaledIntegral_eq 0 k he hes, S_mo_99036.J]
  simp only [polarDensity_zero]

private lemma rescaledIntegral_eq_J' {e : ℝ} (he : 0 < e) (ha : 0 < center - e)
    (hb : center + e < π) (hes : e < sin center / 2) (k : ℝ) :
    e * rescaledIntegral 1 k e = S_mo_99036.J' (center - e) (center + e) (radius e k) := by
  rw [rescaledIntegral_eq 1 k he hes, S_mo_99036.J']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : center - e ≤ center + e)]
  intro θ hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (ha.trans_le hθ.1) (hθ.2.trans_lt hb)
  exact polarDensity_one (div_pos (exp_pos _) hs) hs.ne'

end OMA.P_mo_99036

open OMA.P_mo_99036 in
/-- A smooth downward perturbation increases both integrals on a sufficiently short interval
about the angle with cotangent two. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  obtain ⟨e, he, ha, hb, hes, h₀, h₁⟩ := exists_half_length
  have hab : center - e < center + e := by linarith
  have hadm := admissible_radius he ha hb
  intro h
  rcases h with h | h
  · have hlt := mul_lt_mul_of_pos_left h₀ he
    rw [rescaledIntegral_eq_J he hes 0, rescaledIntegral_eq_J he hes 1, radius_zero] at hlt
    exact hlt.not_ge (h _ _ 1 ha hab hb _ hadm)
  · have hlt := mul_lt_mul_of_pos_left h₁ he
    rw [rescaledIntegral_eq_J' he ha hb hes 0, rescaledIntegral_eq_J' he ha hb hes 1, radius_zero] at hlt
    exact hlt.not_ge (h _ _ 1 ha hab hb _ hadm)
