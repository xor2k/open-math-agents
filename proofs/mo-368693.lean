import OMAStatements.S_mo_368693

open Complex Filter MeasureTheory Set Topology

namespace OMA.Proof_mo_368693

private noncomputable def kernel (z t : ℂ) : ℂ :=
  Complex.exp (z * t - t * Complex.log (1 + t))

private noncomputable def transform (z : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, kernel z (x : ℂ)

private theorem kernel_diff (z t : ℂ) (ht : -1 < t.re) :
    DifferentiableAt ℂ (kernel z) t := by
  have hs : 1 + t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [add_re, one_re]; linarith))
  have hl : DifferentiableAt ℂ (fun u : ℂ => Complex.log (1 + u)) t :=
    (Complex.hasDerivAt_log hs).differentiableAt.comp t
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)
  exact ((differentiableAt_id.const_mul z).sub (differentiableAt_id.mul hl)).cexp

private theorem kernel_param_deriv (z t : ℂ) :
    HasDerivAt (fun u => kernel u t) (t * kernel z t) z := by
  have h := (((hasDerivAt_id z).mul_const t).sub_const
    (t * Complex.log (1 + t))).cexp
  simpa [kernel, mul_comm] using h

private theorem kernel_ray_continuous (z q : ℂ) (hq : q.re = 1) :
    ContinuousOn (fun x : ℝ => kernel z ((x : ℂ) * q)) (Ici 0) := by
  intro x hx
  have hx' : 0 ≤ x := hx
  have ht : -1 < ((x : ℂ) * q).re := by
    simpa [mul_re, hq] using (show (-1 : ℝ) < x by linarith)
  have hc : Continuous (fun y : ℝ => (y : ℂ) * q) :=
    Complex.continuous_ofReal.mul continuous_const
  exact (ContinuousAt.comp' (f := fun y : ℝ => (y : ℂ) * q)
    (kernel_diff z _ ht).continuousAt hc.continuousAt).continuousWithinAt

private theorem kernel_ray_norm_le {z q : ℂ} {x Z K : ℝ} (hx : 0 ≤ x) (hq : q.re = 1)
    (hz : ‖z‖ ≤ Z) (hK : ‖q‖ ≤ K) :
    ‖kernel z ((x : ℂ) * q)‖ ≤ Real.exp (x * ((Z + Real.pi) * K - Real.log (1 + x))) := by
  let t : ℂ := (x : ℂ) * q
  have hZ₀ : 0 ≤ Z := (norm_nonneg z).trans hz
  have hK₀ : 0 ≤ K := (norm_nonneg q).trans hK
  have htre : t.re = x := by simp [t, mul_re, hq]
  have htn : ‖t‖ ≤ x * K := by
    change ‖(x : ℂ) * q‖ ≤ _
    rw [norm_mul, Complex.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left hK hx
  have hlog : Real.log (1 + x) ≤ Real.log ‖1 + t‖ := by
    apply Real.log_le_log (by linarith)
    simpa [htre] using Complex.re_le_norm (1 + t)
  have hmix : t.im * (1 + t).arg ≤ (x * K) * Real.pi := calc
    _ ≤ |t.im * (1 + t).arg| := le_abs_self _
    _ = |t.im| * |(1 + t).arg| := abs_mul _ _
    _ ≤ _ := mul_le_mul ((Complex.abs_im_le_norm t).trans htn) (Complex.abs_arg_le_pi _)
      (abs_nonneg _) (mul_nonneg hx hK₀)
  have hzt : (z * t).re ≤ Z * (x * K) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hz htn (norm_nonneg _) hZ₀
  change ‖kernel z t‖ ≤ _
  rw [kernel, Complex.norm_exp, Real.exp_le_exp, sub_re, mul_re t, log_re, log_im, htre]
  have := mul_le_mul_of_nonneg_left hlog hx
  linarith

private theorem exists_kernel_ray_bound (Z K : ℝ) :
    ∃ C : ℝ, ∀ {z q : ℂ} {x : ℝ}, 0 ≤ x → q.re = 1 → ‖z‖ ≤ Z → ‖q‖ ≤ K →
      ‖kernel z ((x : ℂ) * q)‖ ≤ Real.exp (C - 2 * x) := by
  let d := (Z + Real.pi) * K + 2
  refine ⟨Real.exp d * d, ?_⟩
  intro z q x hx hq hz hK
  have hd : 0 ≤ d := by
    have hZ₀ := (norm_nonneg z).trans hz
    have hK₀ := (norm_nonneg q).trans hK
    dsimp [d]
    positivity
  refine (kernel_ray_norm_le hx hq hz hK).trans (Real.exp_le_exp.mpr ?_)
  have hd' : d - 2 = (Z + Real.pi) * K := by simp [d]
  rw [← hd']
  by_cases h : x ≤ Real.exp d
  · have hlog : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h hd, mul_nonneg hx hlog]
  · have hlog : d ≤ Real.log (1 + x) := by
      rw [← Real.log_exp d]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hlog), mul_nonneg (Real.exp_pos d).le hd]

private theorem exp_bound_integrable (C : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => Real.exp (C - b * x)) (Ioi 0) := by
  simpa only [IntegrableOn, sub_eq_add_neg, neg_mul, Real.exp_add] using
    (exp_neg_integrableOn_Ioi 0 hb).const_mul (Real.exp C)

private theorem self_le_exp (x : ℝ) : x ≤ Real.exp x :=
  (by linarith : x ≤ x + 1).trans (Real.add_one_le_exp x)

private theorem ae_pos : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), 0 < x :=
  ae_restrict_mem measurableSet_Ioi

private theorem kernel_ray_measurable (z q : ℂ) (hq : q.re = 1) :
    AEStronglyMeasurable (fun x : ℝ => kernel z ((x : ℂ) * q)) (volume.restrict (Ioi 0)) :=
  ((kernel_ray_continuous z q hq).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

private theorem kernel_ray_integrable (z q : ℂ) (hq : q.re = 1) :
    IntegrableOn (fun x : ℝ => kernel z ((x : ℂ) * q)) (Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_kernel_ray_bound ‖z‖ ‖q‖
  exact (exp_bound_integrable C (by norm_num : (0 : ℝ) < 2)).mono'
    (kernel_ray_measurable z q hq)
    (ae_pos.mono fun _ hx => hC hx.le hq le_rfl le_rfl)

private theorem kernel_real_measurable (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => kernel z (x : ℂ)) (volume.restrict (Ioi 0)) := by
  simpa using kernel_ray_measurable z 1 one_re

private theorem kernel_real_integrable (z : ℂ) :
    IntegrableOn (fun x : ℝ => kernel z (x : ℂ)) (Ioi 0) := by
  simpa using kernel_ray_integrable z 1 one_re

private theorem transform_entire : Differentiable ℂ transform := by
  intro z
  obtain ⟨C, hC⟩ := exists_kernel_ray_bound (‖z‖ + 1) 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun u (x : ℝ) => kernel u (x : ℂ))
    (F' := fun u (x : ℝ) => (x : ℂ) * kernel u (x : ℂ))
    (bound := fun x : ℝ => Real.exp (C - 1 * x))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall kernel_real_measurable) (kernel_real_integrable z)
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (kernel_real_measurable z))
    ?_ (exp_bound_integrable C zero_lt_one) ?_).2.differentiableAt
  · filter_upwards [ae_pos] with x hx u hu
    have hu' : ‖u‖ ≤ ‖z‖ + 1 := by
      have h := norm_add_le (u - z) z
      rw [sub_add_cancel] at h
      rw [Metric.mem_ball, dist_eq_norm] at hu
      linarith
    have h := hC (q := 1) hx.le one_re hu' (by simp)
    rw [mul_one] at h
    calc
      ‖(x : ℂ) * kernel u (x : ℂ)‖ = x * ‖kernel u (x : ℂ)‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hx.le]
      _ ≤ Real.exp x * Real.exp (C - 2 * x) :=
        mul_le_mul (self_le_exp _) h (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (C - 1 * x) := by rw [← Real.exp_add]; congr 1; ring
  · exact Eventually.of_forall fun x u _ => kernel_param_deriv u (x : ℂ)

private theorem integral_affine {z : ℂ} {P : ℂ → ℂ}
    (hP : ∀ t : ℂ, -1 < t.re → HasDerivAt P (kernel z t) t)
    (a q : ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hpath : ∀ x ∈ Icc 0 b, -1 < (a + (x : ℂ) * q).re) :
    (∫ x in (0 : ℝ)..b, q * kernel z (a + (x : ℂ) * q)) =
      P (a + (b : ℂ) * q) - P a := by
  have hline : Continuous (fun x : ℝ => a + (x : ℂ) * q) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc : ContinuousOn (fun x : ℝ => q * kernel z (a + (x : ℂ) * q)) (Icc 0 b) := by
    intro x hx
    have hc' := ContinuousAt.comp' (f := fun s : ℝ => a + (s : ℂ) * q)
      (kernel_diff z _ (hpath x hx)).continuousAt hline.continuousAt
    exact (continuousAt_const.mul hc').continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Icc 0 b) :
      HasDerivAt (fun s : ℝ => P (a + (s : ℂ) * q))
        (q * kernel z (a + (x : ℂ) * q)) x := by
    have h : HasDerivAt (fun t : ℂ => a + t * q) q (x : ℂ) := by
      simpa using ((hasDerivAt_id (x : ℂ)).mul_const q).const_add a
    simpa [Function.comp_def, mul_comm] using ((hP _ (hpath x hx)).comp (x : ℂ) h).comp_ofReal
  simpa only [ofReal_zero, zero_mul, add_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx)) (hc.intervalIntegrable_of_Icc hb))

private theorem integral_ray {z : ℂ} {P : ℂ → ℂ}
    (hP : ∀ t : ℂ, -1 < t.re → HasDerivAt P (kernel z t) t)
    {q : ℂ} (hq : q.re = 1) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0 : ℝ)..R, q * kernel z ((x : ℂ) * q)) =
      P ((R : ℂ) * q) - P 0 := by
  simpa only [zero_add] using integral_affine hP 0 q hR (fun x hx => by
    rw [zero_add, re_ofReal_mul, hq, mul_one]
    have := hx.1
    linarith)

/-- In the right half-plane the two rays can be joined at real part `R`.
The integral over the joining segment tends to zero as `R → ∞`. -/
private theorem connector_tendsto {z q : ℂ} (hq : q.re = 1) {P : ℂ → ℂ}
    (hP : ∀ t : ℂ, -1 < t.re → HasDerivAt P (kernel z t) t) :
    Tendsto (fun R : ℝ => P ((R : ℂ) * q) - P (R : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_kernel_ray_bound ‖z‖ (1 + ‖q - 1‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun R : ℝ => (‖q - 1‖ * Real.exp C) * Real.exp (-R)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (‖q - 1‖ * Real.exp C)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  let v : ℂ := (R : ℂ) * (q - 1)
  have hline (s : ℝ) : (R : ℂ) + (s : ℂ) * v = (R : ℂ) * (1 + (s : ℂ) * (q - 1)) := by
    dsimp [v]
    ring
  have hre (s : ℝ) : (1 + (s : ℂ) * (q - 1)).re = 1 := by
    simp [hq]
  have hpath (s : ℝ) (_hs : s ∈ Icc 0 1) : -1 < ((R : ℂ) + (s : ℂ) * v).re := by
    rw [hline, re_ofReal_mul, hre, mul_one]
    linarith
  have hseg := integral_affine hP (R : ℂ) v zero_le_one hpath
  have h_end : (R : ℂ) + v = (R : ℂ) * q := by dsimp [v]; ring
  rw [ofReal_one, one_mul, h_end] at hseg
  rw [← hseg]
  have hbound : ‖∫ s in (0 : ℝ)..1, v * kernel z ((R : ℂ) + (s : ℂ) * v)‖ ≤
      R * ‖q - 1‖ * Real.exp (C - 2 * R) := by
    have hpoint (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) :
        ‖v * kernel z ((R : ℂ) + (s : ℂ) * v)‖ ≤ R * ‖q - 1‖ * Real.exp (C - 2 * R) := by
      rw [uIoc_of_le zero_le_one] at hs
      have hq' : ‖1 + (s : ℂ) * (q - 1)‖ ≤ 1 + ‖q - 1‖ := calc
        _ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * (q - 1)‖ := norm_add_le _ _
        _ = 1 + s * ‖q - 1‖ := by rw [norm_one, norm_mul, Complex.norm_of_nonneg hs.1.le]
        _ ≤ _ := by
          simpa only [one_mul] using
            add_le_add_right (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (q - 1))) 1
      rw [norm_mul, hline, show ‖v‖ = R * ‖q - 1‖ by
        change ‖(R : ℂ) * (q - 1)‖ = _
        rw [norm_mul, Complex.norm_of_nonneg hR]]
      exact mul_le_mul_of_nonneg_left (hC hR (hre s) le_rfl hq') (by positivity)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  calc
    _ ≤ R * ‖q - 1‖ * Real.exp (C - 2 * R) := hbound
    _ ≤ Real.exp R * ‖q - 1‖ * Real.exp (C - 2 * R) := by
      gcongr
      exact self_le_exp R
    _ = _ := by
      have he : Real.exp R * Real.exp (C - 2 * R) = Real.exp C * Real.exp (-R) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [mul_right_comm, he]
      ring

private theorem transform_rotate (z q : ℂ) (hq : q.re = 1) :
    transform z = ∫ x : ℝ in Ioi 0, q * kernel z ((x : ℂ) * q) := by
  obtain ⟨P, hP₀⟩ := (convex_halfSpace_re_gt (-1)).exists_forall_hasDerivWithinAt
    (f := kernel z) (fun t ht => (kernel_diff z t ht).differentiableWithinAt)
  have hopen : IsOpen {t : ℂ | -1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP (t : ℂ) (ht : -1 < t.re) : HasDerivAt P (kernel z t) t :=
    (hP₀ t ht).hasDerivAt (hopen.mem_nhds ht)
  have hreal := intervalIntegral_tendsto_integral_Ioi 0 (kernel_real_integrable z) tendsto_id
  have hslant := intervalIntegral_tendsto_integral_Ioi 0
    ((kernel_ray_integrable z q hq).const_mul q) tendsto_id
  have h : Tendsto (fun R : ℝ => P ((R : ℂ) * q) - P (R : ℂ)) atTop
      (𝓝 ((∫ x : ℝ in Ioi 0, q * kernel z ((x : ℂ) * q)) - transform z)) := by
    refine (hslant.sub hreal).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h₁ : (∫ x in (0 : ℝ)..R, kernel z (x : ℂ)) = P (R : ℂ) - P 0 := by
      simpa only [mul_one, one_mul] using integral_ray hP one_re hR
    change (∫ x in (0 : ℝ)..R, q * kernel z ((x : ℂ) * q)) -
      (∫ x in (0 : ℝ)..R, kernel z (x : ℂ)) = _
    rw [integral_ray hP hq hR, h₁]
    abel
  exact (sub_eq_zero.mp (tendsto_nhds_unique h (connector_tendsto hq hP))).symm

private theorem find_ray {w : ℂ} (hw : ‖w‖ = 1) (hw₁ : w ≠ 1) :
    ∃ q : ℂ, q.re = 1 ∧ (w * q).re < 0 := by
  by_cases hi : w.im = 0
  · have hre : w.re ≠ 1 := fun hr => hw₁ (Complex.ext hr (by simpa using hi))
    have hsq := Complex.sq_norm_sub_sq_im w
    rw [hw, hi] at hsq
    have hprod : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
    have hr : w.re = -1 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact (hre (by linarith)).elim
      · linarith
    exact ⟨1, one_re, by simp [hr]⟩
  · refine ⟨⟨1, (w.re + 1) / w.im⟩, rfl, ?_⟩
    change w.re * 1 - w.im * ((w.re + 1) / w.im) < 0
    have h : w.im * ((w.re + 1) / w.im) = w.re + 1 := by field_simp
    rw [h]
    linarith

private theorem kernel_factor (r x : ℝ) (w q : ℂ) :
    q * kernel ((r : ℂ) * w) ((x : ℂ) * q) =
      Complex.exp ((r : ℂ) * ((x : ℂ) * (w * q))) * (q * kernel 0 ((x : ℂ) * q)) := by
  have h : ((r : ℂ) * w) * ((x : ℂ) * q) = (r : ℂ) * ((x : ℂ) * (w * q)) := by ring
  simp only [kernel, h, sub_eq_add_neg, Complex.exp_add, zero_mul, zero_add]
  ring

private theorem transform_decay {w : ℂ} (hw : ‖w‖ = 1) (hw₁ : w ≠ 1) :
    Tendsto (fun r : ℝ => transform ((r : ℂ) * w)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hn⟩ := find_ray hw hw₁
  have h : Tendsto (fun r : ℝ => ∫ x : ℝ in Ioi 0,
      q * kernel ((r : ℂ) * w) ((x : ℂ) * q)) atTop (𝓝 (∫ _ : ℝ in Ioi 0, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => ‖q * kernel 0 ((x : ℂ) * q)‖)
      (Eventually.of_forall fun r => aestronglyMeasurable_const.mul (kernel_ray_measurable _ q hq))
      ?_ ((kernel_ray_integrable 0 q hq).const_mul q).norm ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      filter_upwards [ae_pos] with x hx
      rw [kernel_factor, norm_mul, Complex.norm_exp, re_ofReal_mul, re_ofReal_mul]
      have he : Real.exp (r * (x * (w * q).re)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr
          (mul_nonpos_of_nonneg_of_nonpos hx.le hn.le))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he
        (norm_nonneg (q * kernel 0 ((x : ℂ) * q)))
    · filter_upwards [ae_pos] with x hx
      have hexp : Tendsto (fun r : ℝ => Complex.exp ((r : ℂ) * ((x : ℂ) * (w * q))))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp, re_ofReal_mul]
        have hlin : Tendsto (fun r : ℝ => (x * (w * q).re) * r) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hx hn)
        simpa only [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp hlin
      simpa only [kernel_factor, zero_mul] using
        hexp.mul (tendsto_const_nhds (x := q * kernel 0 ((x : ℂ) * q)))
  simpa only [integral_zero] using h.congr
    (fun r : ℝ => (transform_rotate ((r : ℂ) * w) q hq).symm)

private theorem kernel_real_re (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (kernel (r : ℂ) (x : ℂ)).re = Real.exp (r * x - x * Real.log (1 + x)) := by
  have h : ((Real.log (1 + x) : ℝ) : ℂ) = Complex.log (1 + (x : ℂ)) := by
    rw [Complex.ofReal_log (by linarith : 0 ≤ 1 + x), Complex.ofReal_add, Complex.ofReal_one]
  simp only [kernel, ← h, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
    Complex.ofReal_re]

private theorem transform_lower {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r - 2 * Real.log 3) ≤ ‖transform (r : ℂ)‖ := by
  have hf := kernel_real_integrable (r : ℂ)
  have hfr : IntegrableOn (fun x : ℝ => (kernel (r : ℂ) (x : ℂ)).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp hf
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans hx.1
  have hpoint (x : ℝ) (hx : x ∈ Ioc (1 : ℝ) 2) :
      Real.exp (r - 2 * Real.log 3) ≤ (kernel (r : ℂ) (x : ℂ)).re := by
    have hx₀ : 0 ≤ x := (hsub hx).le
    rw [kernel_real_re r hx₀, Real.exp_le_exp]
    have hlog := Real.log_le_log (by linarith : 0 < 1 + x) (by linarith [hx.2] : 1 + x ≤ 3)
    have hnonneg : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hmul := mul_le_mul hx.2 hlog hnonneg (by norm_num : (0 : ℝ) ≤ 2)
    have hmul' := mul_le_mul_of_nonneg_left hx.1.le hr
    linarith
  calc
    _ ≤ ∫ x in Ioc (1 : ℝ) 2, (kernel (r : ℂ) (x : ℂ)).re := by
      have hfin : volume (Ioc (1 : ℝ) 2) ≠ ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      have h := setIntegral_ge_of_const_le_real measurableSet_Ioc hfin hpoint (hfr.mono_set hsub)
      rwa [Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2), show (2 : ℝ) - 1 = 1 by
        norm_num, mul_one] at h
    _ ≤ ∫ x : ℝ in Ioi 0, (kernel (r : ℂ) (x : ℂ)).re := by
      apply setIntegral_mono_set hfr ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_pos] with x hx
      change 0 ≤ (kernel (r : ℂ) (x : ℂ)).re
      rw [kernel_real_re r hx.le]
      positivity
    _ = (transform (r : ℂ)).re := Complex.reCLM.integral_comp_comm hf
    _ ≤ _ := Complex.re_le_norm _

private theorem transform_growth : Tendsto (fun r : ℝ => ‖transform (r : ℂ)‖) atTop atTop := by
  apply tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun _ => transform_lower)
  apply Real.tendsto_exp_atTop.comp
  simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := -(2 * Real.log 3)))

end OMA.Proof_mo_368693

theorem OMA.solution : type_of% @OMA.S_mo_368693.main := by
  exact ⟨OMA.Proof_mo_368693.transform, OMA.Proof_mo_368693.transform_entire,
    fun _ => OMA.Proof_mo_368693.transform_decay, OMA.Proof_mo_368693.transform_growth⟩
