import OMAStatements.S_mo_366816
import Mathlib
open OMA.S_mo_366816
open Filter MeasureTheory Asymptotics
open scoped Asymptotics Real Topology

open Set
open scoped ComplexConjugate

private noncomputable def qphase (k : ℝ) (z : ℂ) : ℂ :=
  -z ^ 4 + Complex.I * (k : ℂ) * z

private noncomputable def qline (k s x : ℝ) : ℂ :=
  Complex.exp (qphase k ((x : ℂ) + (s : ℂ) * Complex.I))

private lemma qline_norm (k s x : ℝ) :
    ‖qline k s x‖ = Real.exp (-(x ^ 2 - 3 * s ^ 2) ^ 2 + 8 * s ^ 4 - k * s) := by
  rw [qline, Complex.norm_exp]
  congr 1
  simp [qphase, pow_succ, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.mul_re, Complex.mul_im]
  ring

private lemma qline_cont (k s : ℝ) : Continuous (qline k s) := by
  unfold qline qphase
  fun_prop

private lemma qline_bound (k s x B : ℝ) (hs : 0 ≤ s) (hB : s ≤ B) (hk : 0 ≤ k) :
    ‖qline k s x‖ ≤ Real.exp (3 * B ^ 2 + 1 + 8 * B ^ 4) * Real.exp (-(x ^ 2)) := by
  rw [qline_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB0 : 0 ≤ B := hs.trans hB
  have h₂ : s ^ 2 ≤ B ^ 2 := by gcongr
  have h₄ : s ^ 4 ≤ B ^ 4 := by gcongr
  nlinarith [sq_nonneg (x ^ 2 - 3 * s ^ 2 - 1 / 2), mul_nonneg hk hs]

private lemma qline_int (k s : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    Integrable (qline k s) := by
  have hi := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
    (Real.exp (3 * s ^ 2 + 1 + 8 * s ^ 4))
  apply hi.mono' (qline_cont k s).aestronglyMeasurable
  filter_upwards with x
  simpa using qline_bound k s x s hs le_rfl hk

private lemma qline_zero (k x : ℝ) :
    qline k 0 x = (Real.exp (-(x ^ 4)) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  simp [qline, qphase, Complex.exp_add, Complex.ofReal_exp]

private lemma qwhole_limit {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun n : ℝ => ∫ x in -n..n, f x) atTop (𝓝 (∫ x, f x)) := by
  have hu : (⋃ n : ℝ, Ioc (-n) n) = (univ : Set ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨|x| + 1, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h := tendsto_setIntegral_of_monotone (f := f)
    (s := fun n : ℝ => Ioc (-n) n) (fun _ => measurableSet_Ioc)
    (fun a b hab => Ioc_subset_Ioc_left (neg_le_neg hab) |>.trans (Ioc_subset_Ioc_right hab))
    hf.integrableOn
  rw [hu, Measure.restrict_univ] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with n hn
  exact (intervalIntegral.integral_of_le (by linarith : -n ≤ n)).symm

private lemma qshift (k s : ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    (∫ x, qline k 0 x) = ∫ x, qline k s x := by
  let f : ℂ → ℂ := fun z => Complex.exp (qphase k z)
  have hd : Differentiable ℂ f := by
    unfold f qphase
    fun_prop
  have hr (n : ℝ) :
      ((∫ x in -n..n, qline k 0 x) - ∫ x in -n..n, qline k s x) =
        -(Complex.I • ∫ y in 0..s, qline k y n) +
          Complex.I • ∫ y in 0..s, qline k y (-n) := by
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (-(n : ℂ)) ((n : ℂ) + (s : ℂ) * Complex.I) hd.differentiableOn
    simp [qline, f, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at H ⊢
    have h := sub_eq_zero.mp H
    linear_combination h
  have hv (e : ℝ) (he : e ^ 2 = 1) :
      Tendsto (fun n : ℝ => ∫ y in 0..s, qline k y (e * n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℝ =>
        (Real.exp (3 * s ^ 2 + 1 + 8 * s ^ 4) * Real.exp (-(n ^ 2))) * s)
        atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℝ => -(n ^ 2)) atTop atBot := by
        apply tendsto_atBot.2
        intro b
        filter_upwards [eventually_ge_atTop (|b| + 1)] with n hn
        nlinarith [neg_abs_le b, abs_nonneg b]
      simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hh)).mul
        (tendsto_const_nhds (x := s))
    apply squeeze_zero_norm' _ ht
    filter_upwards with n
    have hb (y : ℝ) (hy : y ∈ uIoc 0 s) :
        ‖qline k y (e * n)‖ ≤ Real.exp (3 * s ^ 2 + 1 + 8 * s ^ 4) * Real.exp (-(n ^ 2)) := by
      rw [uIoc_of_le hs] at hy
      simpa [mul_pow, he] using qline_bound k y (e * n) s hy.1.le hy.2 hk
    simpa [abs_of_nonneg hs] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h₁ := hv 1 (by norm_num)
  have h₂ := hv (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at h₁ h₂
  have hz : Tendsto (fun n : ℝ =>
      -(Complex.I • ∫ y in 0..s, qline k y n) +
        Complex.I • ∫ y in 0..s, qline k y (-n)) atTop (𝓝 0) := by
    simpa using (h₁.const_smul Complex.I).neg.add (h₂.const_smul Complex.I)
  have hh := (qwhole_limit (qline_int k 0 le_rfl hk)).sub
    (qwhole_limit (qline_int k s hs hk))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hh.congr' (Eventually.of_forall hr)) hz)

private noncomputable def qd : ℂ := (Real.sqrt 3 : ℝ) + Complex.I
private noncomputable def qb : ℂ := 6 * qd ^ 2
private noncomputable def qθ (s : ℝ) : ℝ := 24 * Real.sqrt 3 * s ^ 4
private noncomputable def qA (s : ℝ) : ℝ := -24 * s ^ 4
private noncomputable def qg (u : ℝ) : ℂ := Complex.exp (-qb * (u : ℂ) ^ 2)
private noncomputable def qF (s u : ℝ) : ℂ :=
  Complex.exp (-qb * (u : ℂ) ^ 2 - 4 * qd * (u : ℂ) ^ 3 * ((s⁻¹ : ℝ) : ℂ) ^ 2
    - (u : ℂ) ^ 4 * ((s⁻¹ : ℝ) : ℂ) ^ 4)
private noncomputable def qS (s : ℝ) : Set ℝ := Ioi (-(Real.sqrt 3 * s ^ 2))
private noncomputable def qE (s : ℝ) : ℂ :=
  Complex.exp ((qA s : ℂ) + (qθ s : ℂ) * Complex.I)
private lemma qsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma qsqrtC : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast qsqrt
private lemma qdcube : qd ^ 3 = 8 * Complex.I := by
  unfold qd
  linear_combination
    (((Real.sqrt 3 : ℝ) : ℂ) + 3 * Complex.I) * qsqrtC +
      (3 * ((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) * Complex.I_sq
private lemma qb_eq : qb = 12 + 12 * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  unfold qb qd
  linear_combination 6 * qsqrtC + 6 * Complex.I_sq
private lemma qexp_split (s u : ℝ) (hs : 0 < s) :
    qline (32 * s ^ 3) s (u * s⁻¹ + Real.sqrt 3 * s) = qE s * qF s u := by
  rw [qline, qE, qF, ← Complex.exp_add]
  congr 1
  unfold qphase qA qθ
  push_cast
  have h₀ : (u : ℂ) * (s : ℂ)⁻¹ + ↑(√3) * (s : ℂ) + (s : ℂ) * Complex.I =
      (s : ℂ) * qd + (u : ℂ) * (s : ℂ)⁻¹ := by unfold qd; ring
  rw [h₀]
  unfold qb
  have h₁ : qd ^ 4 = -8 + 8 * ↑(√3) * Complex.I := by
    rw [pow_succ, qdcube]
    unfold qd
    linear_combination 8 * Complex.I_sq
  have hsn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h₃ := qdcube
  unfold qd at h₁ h₃ ⊢
  field_simp
  linear_combination
    -(s : ℂ) ^ 8 * h₁ -
      (4 * (s : ℂ) ^ 6 * (u : ℂ)) * h₃
    + 32 * (s : ℂ) ^ 8 * Complex.I_sq

private lemma qE_norm (s : ℝ) : ‖qE s‖ = Real.exp (qA s) := by
  simp [qE, Complex.norm_exp, Complex.add_re, Complex.mul_re]

private lemma qmajor (s u : ℝ) (hs : 0 < s) :
    ‖(qS s).indicator (qF s) u‖ ≤ Real.exp (-3 * u ^ 2) := by
  by_cases hu : u ∈ qS s
  · rw [indicator_of_mem hu]
    let x := u * s⁻¹ + Real.sqrt 3 * s
    have hx : 0 < x := by
      change -(Real.sqrt 3 * s ^ 2) < u at hu
      dsimp [x]
      rw [← div_eq_mul_inv, ← neg_lt_iff_pos_add]
      apply (lt_div_iff₀ hs).2
      nlinarith
    have hy : x ^ 2 - 3 * s ^ 2 = (u * s⁻¹) * (x + Real.sqrt 3 * s) := by
      dsimp [x]
      linear_combination s ^ 2 * qsqrt
    have hb : (Real.sqrt 3) ≤ s⁻¹ * (x + Real.sqrt 3 * s) := by
      have hh : Real.sqrt 3 ≤ s⁻¹ * x + Real.sqrt 3 :=
        le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hs.le) hx.le)
      rwa [mul_add, show s⁻¹ * (Real.sqrt 3 * s) = Real.sqrt 3 by field_simp] 
    have hc : 3 ≤ (s⁻¹ * (x + Real.sqrt 3 * s)) ^ 2 := by
      calc
        3 = (√3) ^ 2 := qsqrt.symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hb 2
    have he : 3 * u ^ 2 ≤ (x ^ 2 - 3 * s ^ 2) ^ 2 := by
      rw [hy, mul_assoc, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg u)]
    have hh := congrArg norm (qexp_split s u hs)
    rw [norm_mul, qE_norm, qline_norm] at hh
    change Real.exp (-(x ^ 2 - 3 * s ^ 2) ^ 2 + 8 * s ^ 4 - 32 * s ^ 3 * s) = _ at hh
    rw [show -(x ^ 2 - 3 * s ^ 2) ^ 2 + 8 * s ^ 4 - 32 * s ^ 3 * s =
      qA s + -(x ^ 2 - 3 * s ^ 2) ^ 2 by unfold qA; ring, Real.exp_add] at hh
    rw [← mul_left_cancel₀ (Real.exp_pos (qA s)).ne' hh]
    exact Real.exp_le_exp.mpr (by linarith)
  · simp [indicator_of_notMem hu, (Real.exp_pos _).le]

private lemma qlocal_limit :
    Tendsto (fun s : ℝ => ∫ u, (qS s).indicator (qF s) u)
      atTop (𝓝 (∫ u, qg u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => Real.exp (-3 * u ^ 2))
  · filter_upwards with s
    apply StronglyMeasurable.aestronglyMeasurable
    unfold qS
    apply StronglyMeasurable.indicator _ measurableSet_Ioi
    apply Continuous.stronglyMeasurable
    unfold qF
    fun_prop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact Eventually.of_forall fun u => qmajor s u hs
  · exact integrable_exp_neg_mul_sq (by norm_num)
  · filter_upwards with u
    have hi : Tendsto (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have ht : Tendsto (fun s : ℝ => qF s u) atTop (𝓝 (qg u)) := by
      unfold qF qg
      have h := ((tendsto_const_nhds (x := -qb * (u : ℂ) ^ 2)).sub
        ((tendsto_const_nhds (x := 4 * qd * (u : ℂ) ^ 3)).mul (hi.pow 2))).sub
        ((tendsto_const_nhds (x := (u : ℂ) ^ 4)).mul (hi.pow 4))
      simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp h
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (|u| + 1)] with s hs
    apply (indicator_of_mem _ _).symm
    change -(√3 * s ^ 2) < u
    have hp : (1 : ℝ) ≤ √3 := by nlinarith [Real.sqrt_nonneg 3, qsqrt]
    nlinarith [neg_abs_le u, abs_nonneg u, mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg s)]

private lemma qreflect (f g : ℝ → ℂ) (hf : Integrable f)
    (h : ∀ x, f (-x) = g x) :
    (∫ x, f x) = (∫ x in Ioi 0, f x) + ∫ x in Ioi 0, g x := by
  rw [← integral_add_compl measurableSet_Ioi hf]
  congr 1
  rw [← integral_indicator measurableSet_Ioi.compl, ← integral_indicator measurableSet_Ioi]
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding ((Ioi (0 : ℝ))ᶜ.indicator f)
  rw [← hm]
  apply integral_congr_ae
  have ha : ∀ᵐ x : ℝ, x ≠ 0 := by
    exact ae_iff.mpr (by simp)
  filter_upwards [ha] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx <;>
    simp [indicator, mem_Ioi, h, hx, not_lt.mpr hx.le]

private lemma qline_reflect (k s x : ℝ) :
    qline k s (-x) = conj (qline k s x) := by
  rw [qline, qline, ← Complex.exp_conj]
  congr 1
  simp [qphase]
  ring

private lemma qaffine (s : ℝ) (hs : 0 < s) :
    (∫ x in Ioi 0, qline (32 * s ^ 3) s x) =
        ((s⁻¹ : ℝ) : ℂ) * qE s * ∫ u, (qS s).indicator (qF s) u := by
  let f := (Ioi (0 : ℝ)).indicator (qline (32 * s ^ 3) s)
  have he (u : ℝ) :
      f (u * s⁻¹ + √3 * s) = qE s * (qS s).indicator (qF s) u := by
    have hh : u * s⁻¹ + √3 * s ∈ Ioi (0 : ℝ) ↔ u ∈ qS s := by
      change 0 < u * s⁻¹ + √3 * s ↔ -(√3 * s ^ 2) < u
      rw [← div_eq_mul_inv, ← neg_lt_iff_pos_add, lt_div_iff₀ hs]
      ring_nf
    by_cases hu : u ∈ qS s
    · simp [f, indicator_of_mem hu, indicator_of_mem (hh.mpr hu), qexp_split s u hs]
    · simp [f, indicator_of_notMem hu, indicator_of_notMem (hh.not.mpr hu)]
  have he' : (∫ u, f (u * s⁻¹ + √3 * s)) =
      qE s * ∫ u, (qS s).indicator (qF s) u := by
    simp_rw [he, integral_const_mul]
  have hchange : (∫ u, f (u * s⁻¹ + √3 * s)) = (s : ℂ) * ∫ x, f x := by
    rw [show (fun u : ℝ => f (u * s⁻¹ + √3 * s)) =
      (fun u : ℝ => (fun x : ℝ => f (x + √3 * s)) (s⁻¹ * u)) by
        funext u; rw [mul_comm]]
    rw [Measure.integral_comp_mul_left (fun x : ℝ => f (x + √3 * s)) s⁻¹]
    have htr := (measurePreserving_add_right (volume : Measure ℝ) (√3 * s)).integral_comp
      (Homeomorph.addRight (√3 * s)).measurableEmbedding f
    rw [htr]
    simp [abs_of_pos hs, Complex.real_smul]
  rw [hchange] at he'
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ x, f x) = _
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  linear_combination he'

private noncomputable def qG : ℂ := ∫ u, qg u
private noncomputable def qC : ℝ := Real.sqrt (Real.pi / 24)
private lemma qG_eval : qG = (qC : ℂ) * (↑(√3) / 2 - Complex.I / 2) := by
  have hb : 0 < qb.re := by simp [qb_eq, Complex.add_re, Complex.mul_re]
  have hbn : qb ≠ 0 := fun h => by simp [h] at hb
  have hpn : (↑Real.pi / qb : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hbn
  have hh : qG = (↑Real.pi / qb : ℂ) ^ ((1 : ℂ) / 2) := integral_gaussian_complex hb
  have hsq : qG ^ 2 = ↑Real.pi / qb := by
    rw [hh, pow_two, ← Complex.cpow_add _ _ hpn, show (1 : ℂ) / 2 + 1 / 2 = 1 by ring,
      Complex.cpow_one]
  have hG : 0 ≤ qG.re := by
    rw [hh, Complex.cpow_def, if_neg hpn, Complex.exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    have hlog := Complex.neg_pi_lt_arg (↑Real.pi / qb)
    have hlog' := Complex.arg_le_pi (↑Real.pi / qb)
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, Complex.log_im]
    exact ⟨by linarith, by linarith⟩
  let w : ℂ := (qC : ℂ) * (↑(√3) / 2 - Complex.I / 2)
  have hw : w ^ 2 = ↑Real.pi / qb := by
    apply (eq_div_iff hbn).2
    have hc : (qC : ℂ) ^ 2 = (↑Real.pi : ℂ) / 24 := by
      have h := Real.sq_sqrt (show 0 ≤ Real.pi / 24 by positivity)
      exact_mod_cast h
    unfold w
    rw [mul_pow, hc, qb_eq]
    linear_combination
      ((↑Real.pi : ℂ) * (1 + ↑(√3) * Complex.I - 2 * Complex.I ^ 2) / 8) * qsqrtC +
      ((↑Real.pi : ℂ) * (-5 + (↑(√3) : ℂ) * Complex.I) / 8) * Complex.I_sq
  have hwr : 0 < w.re := by
    simp [w, Complex.mul_re, Complex.div_re, Complex.sub_re, qC]
    positivity
  have hd : (qG - w) * (qG + w) = 0 := by linear_combination hsq - hw
  rcases mul_eq_zero.mp hd with h | h
  · exact sub_eq_zero.mp h
  · have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith

private lemma qrot_re (s : ℝ) :
    (qE s * qG).re = Real.exp (qA s) * qC * Real.cos (qθ s - Real.pi / 6) := by
  rw [qE, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, qG_eval, Real.cos_sub,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  simp [-Complex.ofReal_exp, -Complex.ofReal_cos, -Complex.ofReal_sin,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private noncomputable def qD : ℝ := (2 : ℝ) ^ (5 / 3 : ℝ)
private noncomputable def qt (k : ℝ) : ℝ := (k / 32) ^ (1 / 3 : ℝ)

private lemma qt_cube (k : ℝ) (hk : 0 ≤ k) : 32 * qt k ^ 3 = k := by
  unfold qt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  ring

private lemma qt_lim : Tendsto qt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (32 * (max b 1) ^ 3)] with k hk
  have h₀ : 0 ≤ k := le_trans (by positivity) hk
  have h₁ : 0 ≤ qt k := Real.rpow_nonneg (by positivity) _
  have h₂ := qt_cube k h₀
  have h₃ : (max b 1) ^ 3 ≤ qt k ^ 3 := by linarith
  exact (le_max_left _ _).trans ((pow_le_pow_iff_left₀ (by positivity) h₁ (by decide : 3 ≠ 0)).mp h₃)

private lemma qpow (s p : ℝ) (hs : 0 < s) :
    (32 * s ^ 3) ^ p = (2 : ℝ) ^ (5 * p) * s ^ (3 * p) := by
  rw [Real.mul_rpow (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul hs.le]
  norm_num

private lemma qscale (s : ℝ) (hs : 0 < s) :
    s⁻¹ = qD * (32 * s ^ 3) ^ (-(1 / 3) : ℝ) := by
  rw [qpow _ _ hs, qD, show (5 : ℝ) * -(1 / 3) = -(5 / 3) by norm_num,
    show (3 : ℝ) * -(1 / 3) = -1 by norm_num, Real.rpow_neg_one, ← mul_assoc,
    ← Real.rpow_add (by norm_num)]
  norm_num

private lemma qrate (s : ℝ) (hs : 0 < s) :
    (3 * (2 : ℝ) ^ (1 / 3 : ℝ) / 16) * (32 * s ^ 3) ^ (4 / 3 : ℝ) =
      24 * s ^ 4 := by
  rw [qpow _ _ hs, show (3 : ℝ) * (4 / 3) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have h : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (5 * (4 / 3) : ℝ) = 128 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 3 : ℝ) + 5 * (4 / 3) = (7 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  calc
    _ = (3 / 16 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (5 * (4 / 3) : ℝ)) * s ^ 4 := by ring
    _ = _ := by rw [h]; ring

private lemma qcoef :
    2 * qD * qC = (2 : ℝ) ^ (7 / 6 : ℝ) * Real.sqrt (Real.pi / 3) := by
  have h : qC = (2 : ℝ) ^ (-(3 / 2) : ℝ) * Real.sqrt (Real.pi / 3) := by
    unfold qC
    rw [show Real.pi / 24 = (8 : ℝ)⁻¹ * (Real.pi / 3) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h, qD, ← mul_assoc]
  calc
    2 * (2 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (-(3 / 2) : ℝ) * √(π / 3) =
        ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (-(3 / 2) : ℝ)) *
          √(π / 3) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2
      norm_num

private noncomputable def qJ (s : ℝ) : ℂ := ∫ u, (qS s).indicator (qF s) u
private noncomputable def qP (s : ℝ) : ℂ := ((s⁻¹ : ℝ) : ℂ) * qE s
private noncomputable def qDecay : ℝ := 3 * (2 : ℝ) ^ (1 / 3 : ℝ) / 16
private noncomputable def qEnv (k : ℝ) : ℝ :=
  k ^ (-(1 / 3) : ℝ) * Real.exp (-qDecay * k ^ (4 / 3 : ℝ))
private noncomputable def qLead (k : ℝ) : ℝ :=
  (2 : ℝ) ^ (7 / 6 : ℝ) * Real.sqrt (Real.pi / 3) * qEnv k *
    Real.cos (Real.sqrt 3 * qDecay * k ^ (4 / 3 : ℝ) - Real.pi / 6)

private lemma qenv_exp (s : ℝ) (hs : 0 < s) :
    -qDecay * (32 * s ^ 3) ^ (4 / 3 : ℝ) = qA s := by
  calc
    _ = -(qDecay * (32 * s ^ 3) ^ (4 / 3 : ℝ)) := by ring
    _ = qA s := by unfold qDecay qA; rw [qrate s hs]; ring

private lemma qP_norm (s : ℝ) (hs : 0 < s) :
    ‖qP s‖ = qD * qEnv (32 * s ^ 3) := by
  rw [qP, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    qE_norm, qscale s hs]
  unfold qEnv
  rw [qenv_exp s hs]
  ring

private lemma qLead_eq (s : ℝ) (hs : 0 < s) :
    (qLead (32 * s ^ 3) : ℂ) = qP s * qG + conj (qP s * qG) := by
  rw [Complex.add_conj]
  congr 1
  rw [qP, mul_assoc]
  rw [show (((s⁻¹ : ℝ) : ℂ) * (qE s * qG)).re =
    s⁻¹ * (qE s * qG).re by simp [Complex.mul_re]]
  rw [qrot_re, qLead, qEnv, ← qcoef, qscale s hs]
  rw [qenv_exp s hs]
  have hθ : √3 * qDecay * (32 * s ^ 3) ^ (4 / 3 : ℝ) = qθ s := by
    rw [mul_assoc]
    unfold qDecay qθ
    rw [qrate s hs]
    ring
  rw [hθ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_366816.main := by
  constructor
  · intro k
    change Integrable (fun x : ℝ => (Real.exp (-(x ^ 4)) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
    simp_rw [← qline_zero]
    have hi := qline_int 0 0 le_rfl le_rfl
    apply hi.mono (qline_cont k 0).aestronglyMeasurable
    exact Eventually.of_forall fun x => by rw [qline_norm, qline_norm]; simp
  · change (fun k : ℝ =>
      (∫ x : ℝ, (Real.exp (-(x ^ 4)) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) - (qLead k : ℂ))
      =o[atTop] qEnv
    simp_rw [← qline_zero]
    rw [isLittleO_iff]
    intro c hc
    have hD : 0 < qD := by unfold qD; positivity
    have hlim : Tendsto (fun k => qJ (qt k) - qG) atTop (𝓝 0) := by
      have h : Tendsto (fun k => qJ (qt k)) atTop (𝓝 qG) := qlocal_limit.comp qt_lim
      simpa using h.sub (tendsto_const_nhds (x := qG))
    have hsmall := (Metric.tendsto_nhds.mp hlim) (c / (2 * qD)) (by positivity)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with k hk hsmall
    let s := qt k
    have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
    have hks : 32 * s ^ 3 = k := qt_cube k hk.le
    have hI : (∫ x, qline k 0 x) = qP s * qJ s + conj (qP s * qJ s) := by
      rw [← hks, qshift _ _ hs.le (by positivity)]
      rw [qreflect _ _ (qline_int _ _ hs.le (by positivity)) (qline_reflect _ _),
        integral_conj, qaffine _ hs]
      rfl
    have hL := qLead_eq s hs
    rw [hks] at hL
    rw [hI, hL]
    let z := qP s * (qJ s - qG)
    have hz : qP s * qJ s + conj (qP s * qJ s) -
        (qP s * qG + conj (qP s * qG)) = z + conj z := by
      simp only [z, mul_sub, map_sub]
      abel
    rw [hz]
    have hEnv : 0 ≤ qEnv k := by unfold qEnv; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hEnv]
    calc
      ‖z + conj z‖ ≤ ‖z‖ + ‖z‖ := by simpa using norm_add_le z (conj z)
      _ = 2 * (qD * qEnv k) * ‖qJ s - qG‖ := by
        rw [show ‖z‖ = ‖qP s‖ * ‖qJ s - qG‖ by exact norm_mul _ _,
          qP_norm s hs, hks]
        ring
      _ ≤ 2 * (qD * qEnv k) * (c / (2 * qD)) := by
        rw [dist_zero_right] at hsmall
        exact mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _ = c * qEnv k := by field_simp
