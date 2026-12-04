import OMAStatements.S_mo_407189
open OMA.S_mo_407189
open MeasureTheory Filter Set
open scoped Topology ENNReal

private instance : HasBesicovitchCovering Circle := by
  obtain ⟨N, τ, hτ, hN⟩ := (inferInstance : HasBesicovitchCovering ℂ)
  constructor
  refine ⟨N, τ, hτ, ⟨fun cfg => hN.false ?_⟩⟩
  exact
    { c := fun i => (cfg.c i : ℂ)
      r := cfg.r
      rpos := cfg.rpos
      h := cfg.h
      hlast := cfg.hlast
      inter := cfg.inter }

private lemma circle_exp_dist (a b : ℝ) (h : |a - b| ≤ 1) :
    dist (Circle.exp a) (Circle.exp b) ≤ 2 * |a - b| := by
  change dist (↑(Circle.exp a) : ℂ) ↑(Circle.exp b) ≤ _
  rw [Circle.coe_exp, Circle.coe_exp, dist_eq_norm]
  have he : (a : ℂ) * Complex.I =
      (b : ℂ) * Complex.I + ((a - b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hn : ‖((a - b : ℝ) : ℂ) * Complex.I‖ = |a - b| := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [he, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [hn] using Complex.norm_exp_sub_one_le (hn.trans_le h)

private lemma circle_exp_cont : Continuous Circle.exp := by
  apply continuous_induced_rng.2
  change Continuous (fun t : ℝ => ((Circle.exp t : Circle) : ℂ))
  simp only [Circle.coe_exp]
  fun_prop

private noncomputable def circleLength407 : Measure Circle :=
  Measure.map Circle.exp (volume.restrict (Icc (-Real.pi - 1) (Real.pi + 1)))

private instance : IsFiniteMeasure circleLength407 := by
  let : IsFiniteMeasure (volume.restrict (Icc (-Real.pi - 1) (Real.pi + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  unfold circleLength407
  infer_instance

private lemma circleLength407_ball (w : Circle) {s : ℝ} (hs' : s ≤ 1) :
    ENNReal.ofReal s ≤ circleLength407 (Metric.closedBall w s) := by
  let a := (w : ℂ).arg
  have ha : |a| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hw : Circle.exp a = w := Circle.exp_arg w
  rw [circleLength407, Measure.map_apply circle_exp_cont.measurable Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply (circle_exp_cont.measurable Metric.isClosed_closedBall.measurableSet)]
  calc
    ENNReal.ofReal s = volume (Icc (a - s / 2) (a + s / 2)) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    _ ≤ _ := by
      apply measure_mono
      intro b hb
      rcases hb with ⟨hl, hu⟩
      have hab : |b-a| ≤ s/2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha' := abs_le.mp ha
      constructor
      · change dist (Circle.exp b) w ≤ s
        rw [← hw]
        exact (circle_exp_dist b a (hab.trans (by linarith))).trans (by linarith)
      · exact ⟨by linarith [ha'.1], by linarith [ha'.2]⟩

private lemma poisson_den_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℝ) :
    0 < (1-r)^2+r*s^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr')) (mul_nonneg hr.le (sq_nonneg _))

private lemma poisson_num_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]

private lemma poisson_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (s : ℝ) :
    0 < kernel r s := div_pos (poisson_num_pos hr hr') (poisson_den_pos hr hr' s)

private lemma poisson_cont {r : ℝ} (hr : 0 < r) (hr' : r < 1) (w : Circle) :
    Continuous (fun z : Circle => kernel r (dist z w)) := by
  unfold kernel
  apply continuous_const.div (by fun_prop)
  intro z
  exact (poisson_den_pos hr hr' _).ne'

private lemma poisson_level {r δ t : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hδ : 0 < δ) (ht : 0 < t) (ht' : t ≠ kernel r 0 - kernel r δ) (w : Circle) :
    {z : Circle | t ≤ max (kernel r (dist z w) - kernel r δ) 0} = ∅ ∨
    ∃ s ∈ Ioo (0 : ℝ) δ,
      {z : Circle | t ≤ max (kernel r (dist z w) - kernel r δ) 0} =
        Metric.closedBall w s := by
  let u := t + kernel r δ
  have hu : 0 < u := add_pos ht (poisson_pos hr hr' _)
  let A := (1-r^2)/u - (1-r)^2
  have hlevel (z : Circle) :
      t ≤ max (kernel r (dist z w) - kernel r δ) 0 ↔ r * dist z w ^ 2 ≤ A := by
    rw [le_max_iff]
    have hn : ¬ t ≤ 0 := not_le.mpr ht
    simp only [hn, or_false]
    rw [le_sub_iff_add_le]
    change u ≤ (1-r^2)/((1-r)^2+r*dist z w^2) ↔
      r * dist z w ^ 2 ≤ (1-r^2)/u - (1-r)^2
    conv_rhs => rw [le_sub_iff_add_le, le_div_iff₀ hu]
    rw [le_div_iff₀ (poisson_den_pos hr hr' _), mul_comm u, add_comm ((1-r)^2)]
  by_cases hA : A < 0
  · left
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, hlevel]
    exact iff_false_intro (not_le_of_gt (hA.trans_le (mul_nonneg hr.le (sq_nonneg _))))
  · have hA' : 0 ≤ A := le_of_not_gt hA
    let s := Real.sqrt (A/r)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s^2 = A/r := Real.sq_sqrt (div_nonneg hA' hr.le)
    have hrs : r*s^2 = A := by
      rw [hs2, mul_comm, div_mul_cancel₀ _ hr.ne']
    have hlt : A < r*δ^2 := by
      dsimp [A]
      apply sub_lt_iff_lt_add.mpr
      apply (div_lt_iff₀ hu).2
      have hh := (div_lt_iff₀ (poisson_den_pos hr hr' δ)).1
        (show kernel r δ < u by dsimp [u]; linarith)
      linarith only [hh, mul_comm u ((1-r)^2+r*δ^2), add_comm ((1-r)^2) (r*δ^2)]
    have hsδ : s < δ := by
      by_contra! h
      have hh : δ^2 ≤ s^2 := (sq_le_sq₀ hδ.le hs).2 h
      exact (not_lt_of_ge (hrs ▸ mul_le_mul_of_nonneg_left hh hr.le)) hlt
    have hset :
        {z : Circle | t ≤ max (kernel r (dist z w) - kernel r δ) 0} =
          Metric.closedBall w s := by
      ext z
      simp only [mem_ofPred_eq, Metric.mem_closedBall, hlevel, ← hrs,
        mul_le_mul_iff_right₀ hr, sq_le_sq₀ dist_nonneg hs]
    right
    refine ⟨s, ⟨lt_of_le_of_ne hs ?_, hsδ⟩, hset⟩
    intro he
    have hz : A = 0 := by rw [← hrs, ← he]; simp
    have hu' : u = kernel r 0 := by
      have hh : (1-r^2)/u = (1-r)^2 := sub_eq_zero.mp hz
      have hh' := (div_eq_iff hu.ne').1 hh
      unfold kernel
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hr'.ne.symm))).2 (by linarith only [hh', mul_comm u ((1-r)^2)])
    exact ht' (by dsimp [u] at hu'; linarith)

private lemma poisson_compare (μ ν : Measure Circle) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : Circle) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ s ∈ Ioo (0 : ℝ) δ, ν (Metric.closedBall w s) ≤ (2⁻¹ : ℝ≥0∞) * μ (Metric.closedBall w s)) :
    part ν w r ≤ (1/2) * part μ w r + ν.real univ * kernel r δ := by
  let k := fun z : Circle => kernel r (dist z w)
  let c := kernel r δ
  let f := fun z : Circle => max (k z - c) 0
  have hc : 0 ≤ c := (poisson_pos hr hr' δ).le
  have hk : Continuous k := poisson_cont hr hr' w
  have hf : Continuous f := (hk.sub continuous_const).max continuous_const
  have hki (ρ : Measure Circle) [IsFiniteMeasure ρ] : Integrable k ρ :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi (ρ : Measure Circle) [IsFiniteMeasure ρ] : Integrable f ρ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf0 (ρ : Measure Circle) : 0 ≤ᵐ[ρ] f := Eventually.of_forall fun _ => le_max_right _ _
  have hlin :
      (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ (2⁻¹ : ℝ≥0∞) * (∫⁻ z, ENNReal.ofReal (f z) ∂μ) := by
    rw [lintegral_eq_lintegral_meas_le ν (hf0 ν) hf.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_le μ (hf0 μ) hf.measurable.aemeasurable,
      ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ kernel r 0 - kernel r δ := by simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
      ae_restrict_of_ae hne] with t ht ht'
    rcases poisson_level hr hr' hδ ht ht' w with he | ⟨s, hs, he⟩
    · change ν {z | t ≤ f z} ≤ (2⁻¹ : ℝ≥0∞) * μ {z | t ≤ f z}
      change {z | t ≤ f z} = ∅ at he
      simp [he]
    · change ν {z | t ≤ f z} ≤ (2⁻¹ : ℝ≥0∞) * μ {z | t ≤ f z}
      change {z | t ≤ f z} = Metric.closedBall w s at he
      simpa only [he] using h s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi ν) (hf0 ν),
    ← ofReal_integral_eq_lintegral_ofReal (hfi μ) (hf0 μ)] at hlin
  have hreal : (∫ z, f z ∂ν) ≤ (1/2) * (∫ z, f z ∂μ) := by
    have hn (ρ : Measure Circle) : 0 ≤ ∫ z, f z ∂ρ := integral_nonneg_of_ae (hf0 ρ)
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hlin
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn μ), ENNReal.toReal_ofReal (hn ν),
      one_div] using hh
  have hν : part ν w r ≤ (∫ z, f z ∂ν) + ν.real univ * c := by
    change (∫ z, k z ∂ν) ≤ _
    rw [← smul_eq_mul, ← integral_const, ← integral_add (hfi ν) (integrable_const c)]
    exact integral_mono (hki ν) ((hfi ν).add (integrable_const c)) fun z => by
      have hh : k z - c ≤ f z := le_max_left _ _
      dsimp
      linarith
  have hμ : (∫ z, f z ∂μ) ≤ part μ w r := by
    apply integral_mono (hfi μ) (hki μ)
    intro z
    exact max_le (sub_le_self _ hc) (poisson_pos hr hr' _).le
  dsimp only [c] at hν
  linarith

private lemma poisson_lower (μ : Measure Circle) [IsFiniteMeasure μ] (w : Circle)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    μ.real (Metric.closedBall w (1-r)) / (2*(1-r)) ≤ part μ w r := by
  classical
  let B := Metric.closedBall w (1-r)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let c : ℝ := 1 / (2*(1-r))
  have hs : 0 < 1-r := sub_pos.mpr hr'
  have hc : 0 < 2*(1-r) := by positivity
  have hi : Integrable (B.indicator (fun _ : Circle => c)) μ :=
    (integrable_const c).indicator hB
  have hh : (∫ z, B.indicator (fun _ : Circle => c) z ∂μ) ≤ part μ w r := by
    apply integral_mono hi ((poisson_cont hr hr' w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have hd : dist z w ≤ 1-r := hz
      have hd₂ := (sq_le_sq₀ (dist_nonneg (x := z) (y := w)) hs.le).2 hd
      have hden : (1-r)^2 + r*dist z w^2 ≤ 2*(1-r)^2 := by
        have hprod := mul_le_mul_of_nonneg_left hd₂ hr.le
        nlinarith [mul_nonneg (le_of_lt hs) (sq_nonneg (1-r))]
      change 1 / (2*(1-r)) ≤ (1-r^2) / ((1-r)^2 + r*dist z w^2)
      apply (div_le_div_iff₀ hc (poisson_den_pos hr hr' _)).2
      nlinarith [mul_nonneg hr.le (sq_nonneg (1-r))]
    · rw [indicator_of_notMem hz]
      exact (poisson_pos hr hr' _).le
  rw [integral_indicator hB, integral_const, measureReal_def, Measure.restrict_apply_univ] at hh
  simpa only [smul_eq_mul, c, mul_one_div, measureReal_def, B] using hh

private lemma poisson_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => kernel r δ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ => kernel r δ) 1 := by
    unfold kernel
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp [hδ.ne']
  have hh : kernel 1 δ = 0 := by simp [kernel]
  rw [← hh]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma poisson_positive_zero (μ ν : Measure Circle) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsing : ν ⟂ₘ μ)
    (h : ∀ w : Circle, Tendsto (fun r => part μ w r - part ν w r)
        (𝓝[<] (1 : ℝ)) (𝓝 0)) : μ = 0 := by
  by_contra hμ
  let : NeBot (ae μ) := ae_neBot.mpr hμ
  have hν := (Besicovitch.vitaliFamily μ).ae_tendsto_rnDeriv ν
  have hρ := (Besicovitch.vitaliFamily μ).ae_tendsto_rnDeriv circleLength407
  have hz := (Measure.rnDeriv_eq_zero ν μ).2 hsing
  have hfinite := circleLength407.rnDeriv_lt_top μ
  have hex : ∀ᵐ w ∂μ, _ := hν.and (hρ.and (hz.and hfinite))
  obtain ⟨w, hwν, hwρ, hwz, hwfin⟩ := hex.exists
  let C := circleLength407.rnDeriv μ w
  let K := C.toReal + 1
  have hK : 0 < K := by positivity
  have hCK : C < ENNReal.ofReal K := by
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hwfin.ne).symm
      _ < ENNReal.ofReal K := (ENNReal.ofReal_lt_ofReal_iff hK).2 (by dsimp [K]; linarith)
  have htν : Tendsto (fun s : ℝ => ν (Metric.closedBall w s) / μ (Metric.closedBall w s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hwz, Pi.zero_apply, Function.comp_def] using
      hwν.comp (Besicovitch.tendsto_filterAt μ w)
  have htρ : Tendsto (fun s : ℝ => circleLength407 (Metric.closedBall w s) / μ (Metric.closedBall w s))
      (𝓝[>] (0 : ℝ)) (𝓝 C) := hwρ.comp (Besicovitch.tendsto_filterAt μ w)
  have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
  have hsmall := (htν.eventually_lt_const hhalf).and (htρ.eventually_lt_const hCK)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hsmall
  have hballs (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) δ) :
      ν (Metric.closedBall w s) ≤ (2⁻¹ : ℝ≥0∞) * μ (Metric.closedBall w s) ∧
      circleLength407 (Metric.closedBall w s) ≤ ENNReal.ofReal K * μ (Metric.closedBall w s) := by
    have hm : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
      ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1] using hs.2, hs.1⟩
    have hp := hδ' hm
    exact ⟨(ENNReal.div_le_iff_le_mul (Or.inr (by norm_num))
      (Or.inl (measure_ne_top μ _))).1 hp.1.le,
      (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl (measure_ne_top μ _))).1 hp.2.le⟩
  have htail : Tendsto (fun r => ν.real univ * kernel r δ)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (poisson_tail hδ)
  have hlim : Tendsto (fun r => part μ w r - part ν w r + ν.real univ * kernel r δ)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa only [add_zero] using (h w).add htail
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), max 0 (1-δ) < r :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt (max_lt (by norm_num) (by linarith))
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      1 / (4*K) ≤ part μ w r - part ν w r + ν.real univ * kernel r δ := by
    filter_upwards [hnear, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with r hr hr'
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
    have hr1 : r < 1 := hr'
    have hs : 0 < 1-r := sub_pos.mpr hr1
    have hsδ : 1-r < δ := by have := (le_max_right 0 (1-δ)).trans_lt hr; linarith
    have hm := (circleLength407_ball w (by linarith)).trans (hballs (1-r) ⟨hs, hsδ⟩).2
    have hm' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hm
    rw [ENNReal.toReal_ofReal hs.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at hm'
    have hlo := poisson_lower μ w hr0 hr1
    have hmass : 1 / (2*K) ≤ part μ w r := by
      apply le_trans _ hlo
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      change 1 * (2*(1-r)) ≤ (μ (Metric.closedBall w (1-r))).toReal * (2*K)
      linarith only [hm', mul_comm K ((μ (Metric.closedBall w (1-r))).toReal)]
    have hcmp := poisson_compare μ ν w hδ hr0 hr1 (fun s hs => (hballs s hs).1)
    have hhalfMass : 1 / (4*K) = (1/2) * (1 / (2*K)) := by
      rw [div_mul_div_comm, ← mul_assoc]
      norm_num
    rw [hhalfMass]
    linarith
  have hn := ge_of_tendsto hlim hbound
  exact (not_le_of_gt (by positivity : 0 < 1 / (4*K))) hn

private lemma signed_poisson_zero (μ : SignedMeasure Circle)
    (h : ∀ w : Circle, Tendsto (signedPart μ w) (𝓝[<] (1 : ℝ)) (𝓝 0)) : μ = 0 := by
  let j := μ.toJordanDecomposition
  have hp : j.posPart = 0 := poisson_positive_zero _ _ j.mutuallySingular.symm h
  have hn : j.negPart = 0 := by
    apply poisson_positive_zero _ _ j.mutuallySingular
    intro w
    simpa only [neg_zero, signedPart, neg_sub] using (h w).neg
  rw [← μ.toSignedMeasure_toJordanDecomposition]
  change j.toSignedMeasure = 0
  simp [JordanDecomposition.toSignedMeasure, hp, hn]

theorem OMA.solution : type_of% @OMA.S_mo_407189.main := by
  intro μ h
  have hre : μ.re = 0 := by
    apply signed_poisson_zero
    intro w
    exact (Complex.continuous_re.tendsto 0).comp (h w)
  have him : μ.im = 0 := by
    apply signed_poisson_zero
    intro w
    exact (Complex.continuous_im.tendsto 0).comp (h w)
  apply VectorMeasure.ext
  intro s _
  have hr := congrArg (fun m : SignedMeasure Circle => m s) hre
  have hi := congrArg (fun m : SignedMeasure Circle => m s) him
  change (μ s).re = 0 at hr
  change (μ s).im = 0 at hi
  exact Complex.ext hr hi
