import OMAStatements.S_mo_383561

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace OMA.Mo383561

open OMA.S_mo_383561

private def intervalLaw : Measure ℝ :=
  (4 : ℝ≥0∞) • volume.restrict (Ioc (1 / 4) (1 / 2))

private instance : IsProbabilityMeasure intervalLaw where
  measure_univ := by
    rw [intervalLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

private lemma ae_intervalLaw : ∀ᵐ u ∂intervalLaw, u ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := 1 / 4) (b := 1 / 2))] with u hu
  exact ⟨hu.1.le, hu.2⟩

private def wave (r : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * r : ℝ) * Complex.I)

private lemma continuous_wave : Continuous wave := by unfold wave; fun_prop

@[simp] private lemma norm_wave (r : ℝ) : ‖wave r‖ = 1 := by
  simp [wave, Complex.norm_exp]

private lemma wave_add (r s : ℝ) : wave (r + s) = wave r * wave s := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma norm_integral_wave_le_one (a b : ℝ) :
    ‖∫ u, wave (a * u + b) ∂intervalLaw‖ ≤ 1 := by
  have h : ∀ᵐ u ∂intervalLaw, ‖wave (a * u + b)‖ ≤ 1 := by simp
  simpa using norm_integral_le_of_norm_le_const h

private lemma norm_integral_wave_le (a b : ℝ) (ha : a ≠ 0) :
    ‖∫ u, wave (a * u + b) ∂intervalLaw‖ ≤ 4 / |a| := by
  let c : ℂ := (-2 * Real.pi * a : ℝ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha)) Complex.I_ne_zero
  have hnormc : ‖c‖ = 2 * Real.pi * |a| := by
    simp [c, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hw (u : ℝ) : wave (a * u) = Complex.exp (c * u) := by
    unfold wave c
    push_cast
    ring_nf
  rw [intervalLaw, integral_smul_measure]
  simp only [wave_add, hw, integral_mul_const, ENNReal.toReal_ofNat, norm_smul, Real.norm_ofNat]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    integral_exp_mul_complex hc, norm_mul, norm_wave, mul_one, norm_div, hnormc]
  have hn : ‖Complex.exp (c * (↑(1 / 2 : ℝ) : ℂ)) -
      Complex.exp (c * (↑(1 / 4 : ℝ) : ℂ))‖ ≤ 2 := by
    simpa only [← hw, norm_wave, one_add_one_eq_two] using
      (norm_sub_le (Complex.exp (c * (↑(1 / 2 : ℝ) : ℂ)))
        (Complex.exp (c * (↑(1 / 4 : ℝ) : ℂ))))
  calc
    _ ≤ 4 * (2 / (2 * Real.pi * |a|)) := by gcongr
    _ ≤ 4 * (2 / (2 * |a|)) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = _ := by ring

/-- Only an interval of length (2delta/|d|) has slope within (delta) of zero. -/
private lemma intervalLaw_small_slope (a d δ : ℝ) (hd : d ≠ 0) (hδ : 0 ≤ δ) :
    intervalLaw.real {u | |a + d * u| ≤ δ} ≤ 8 * δ / |d| := by
  let m := -a / d
  let r := δ / |d|
  have hr : 0 ≤ r := div_nonneg hδ (abs_nonneg d)
  have hs : {u : ℝ | |a + d * u| ≤ δ} ⊆ Icc (m - r) (m + r) := by
    intro u hu
    have he : d * (u - m) = a + d * u := by dsimp [m]; field_simp; ring
    have h : |u - m| ≤ r := by
      apply (le_div_iff₀ (abs_pos.mpr hd)).2
      rw [mul_comm, ← abs_mul, he]
      exact hu
    exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  calc
    _ ≤ intervalLaw.real (Icc (m - r) (m + r)) := measureReal_mono hs
    _ ≤ 4 * volume.real (Icc (m - r) (m + r)) := by
      simp only [intervalLaw, measureReal_ennreal_smul_apply, ENNReal.toReal_ofNat,
        measureReal_restrict_apply measurableSet_Icc]
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono inter_subset_left (by simp [Real.volume_Icc])) (by norm_num)
    _ = 8 * δ / |d| := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      unfold r
      ring

private def phase (a b d : ℝ) (p : ℝ × ℝ) : ℂ :=
  wave (a * p.1 + b * p.2 + d * (p.1 * p.2))

private lemma integrable_phase (a b d : ℝ) :
    Integrable (phase a b d) (intervalLaw.prod intervalLaw) := by
  have hc : Continuous (phase a b d) := by
    unfold phase
    apply continuous_wave.comp
    fun_prop
  exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simp [phase])

private lemma integral_phase (a b d : ℝ) :
    (∫ p, phase a b d p ∂intervalLaw.prod intervalLaw) =
      ∫ v, ∫ u, wave ((a + d * v) * u + b * v) ∂intervalLaw ∂intervalLaw := by
  rw [integral_prod_symm _ (integrable_phase a b d)]
  congr 1
  funext v
  apply integral_congr_ae
  filter_upwards [] with u
  unfold phase
  congr 1
  ring

private lemma integral_phase_swap (a b d : ℝ) :
    (∫ p, phase a b d p ∂intervalLaw.prod intervalLaw) =
      ∫ p, phase b a d p ∂intervalLaw.prod intervalLaw := by
  rw [← integral_prod_swap (phase a b d)]
  apply integral_congr_ae
  filter_upwards [] with p
  unfold phase
  congr 1
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Away from the small-slope set, integrating in the first variable contributes at most
`4 / δ`. On the small-slope set we use the probability bound. -/
private lemma norm_integral_phase_large (a b d δ : ℝ) (hd : d ≠ 0) (hδ : 0 < δ) :
    ‖∫ p, phase a b d p ∂intervalLaw.prod intervalLaw‖ ≤ 8 * δ / |d| + 4 / δ := by
  let bad : Set ℝ := {v | |a + d * v| ≤ δ}
  have hbad : MeasurableSet bad := by
    apply (isClosed_le (f := fun v : ℝ => |a + d * v|) (g := fun _ => δ) (by fun_prop)
      continuous_const).measurableSet
  have hi : Integrable (bad.indicator (fun _ => (1 : ℝ))) intervalLaw :=
    (integrable_const 1).indicator hbad
  rw [integral_phase]
  calc
    _ ≤ ∫ v, bad.indicator (fun _ => (1 : ℝ)) v + 4 / δ ∂intervalLaw := by
      apply norm_integral_le_of_norm_le (hi.add (integrable_const _))
      filter_upwards [] with v
      simp only [Pi.add_apply]
      by_cases hv : v ∈ bad
      · rw [indicator_of_mem hv]
        exact (norm_integral_wave_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
      · rw [indicator_of_notMem hv, zero_add]
        have h : δ < |a + d * v| := lt_of_not_ge hv
        have hn : a + d * v ≠ 0 := abs_pos.mp (hδ.trans h)
        exact (norm_integral_wave_le _ _ hn).trans (by gcongr)
    _ = intervalLaw.real bad + 4 / δ := by
      rw [integral_add hi (integrable_const _), integral_indicator_const 1 hbad]
      simp
    _ ≤ _ := add_le_add_left (intervalLaw_small_slope a d δ hd hδ.le) _

private lemma norm_integral_phase_small (a b d δ : ℝ) (hδ : 0 < δ) (ha : |d| + δ ≤ |a|) :
    ‖∫ p, phase a b d p ∂intervalLaw.prod intervalLaw‖ ≤ 4 / δ := by
  rw [integral_phase]
  have h : ∀ᵐ v ∂intervalLaw, ‖∫ u, wave ((a + d * v) * u + b * v) ∂intervalLaw‖ ≤ 4 / δ := by
    filter_upwards [ae_intervalLaw] with v hv
    have hv' : |v| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    have hvd : |d * v| ≤ |d| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg d) hv'
    have ht := abs_sub_abs_le_abs_add a (d * v)
    have h : δ ≤ |a + d * v| := by linarith
    have hn : a + d * v ≠ 0 := abs_pos.mp (hδ.trans_le h)
    exact (norm_integral_wave_le _ _ hn).trans (by gcongr)
  simpa using norm_integral_le_of_norm_le_const h

private lemma norm_integral_phase_decay (ξ : Space 3) (hξ : 1 ≤ ‖ξ‖) :
    ‖∫ p, phase (ξ 0) (ξ 1) (ξ 2) p ∂intervalLaw.prod intervalLaw‖ ≤ 20 / Real.sqrt ‖ξ‖ := by
  let R := ‖ξ‖
  let δ := Real.sqrt R
  have hR : 0 < R := zero_lt_one.trans_le hξ
  have hδ : 0 < δ := Real.sqrt_pos.2 hR
  have hδsq : δ * δ = R := Real.mul_self_sqrt hR.le
  by_cases hd : R / 2 ≤ |ξ 2|
  · have hd' : 0 < |ξ 2| := (half_pos hR).trans_le hd
    calc
      _ ≤ 8 * δ / |ξ 2| + 4 / δ := norm_integral_phase_large _ _ _ _ (abs_pos.mp hd') hδ
      _ ≤ 16 / δ + 4 / δ := by
        apply add_le_add_left
        apply (div_le_div_iff₀ hd' hδ).2
        nlinarith
      _ = 20 / δ := by ring
  · have hmax : R ≤ |ξ 0| ∨ R ≤ |ξ 1| := by
      by_contra! h
      have h' : ‖ξ‖ < R := (pi_norm_lt_iff hR).2 (by
        intro i
        rw [Real.norm_eq_abs]
        fin_cases i
        · exact h.1
        · exact h.2
        · exact (lt_of_not_ge hd).trans (half_lt_self hR))
      exact (lt_irrefl R) h'
    have hhalf : 0 < R / 2 := half_pos hR
    have hbnd : (4 : ℝ) / (R / 2) ≤ 20 / δ := calc
      _ = 8 / R := by ring
      _ ≤ 8 / δ := by
        gcongr
        exact Real.sqrt_le_self_iff.2 (Or.inr hξ)
      _ ≤ _ := by gcongr; norm_num
    rcases hmax with h | h
    · exact (norm_integral_phase_small _ _ _ _ hhalf (by linarith)).trans hbnd
    · rw [integral_phase_swap]
      exact (norm_integral_phase_small _ _ _ _ hhalf (by linarith)).trans hbnd

private def saddle (p : ℝ × ℝ) : Space 3 :=
  ![p.1, p.2, p.1 * p.2]

private lemma continuous_saddle : Continuous saddle := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.mul continuous_snd

private def input : Measure (Space 3) :=
  (intervalLaw.prod intervalLaw).map saddle

private instance : IsProbabilityMeasure input :=
  Measure.isProbabilityMeasure_map continuous_saddle.measurable.aemeasurable

private lemma input_support :
    ∃ K : Set (Space 3), IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧ input Kᶜ = 0 := by
  let J := Icc (1 / 4 : ℝ) (1 / 2)
  let K := saddle '' (J ×ˢ J)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image continuous_saddle
  refine ⟨K, hK, ?_, ?_⟩
  · rintro _ ⟨⟨u, v⟩, huv, rfl⟩ i
    have hu : u ∈ J := huv.1
    have hv : v ∈ J := huv.2
    have hu0 : 0 < u := by linarith [hu.1]
    have hv0 : 0 < v := by linarith [hv.1]
    have hmul : u * v ≤ (1 / 2) * (1 / 2) :=
      mul_le_mul hu.2 hv.2 hv0.le (by norm_num)
    fin_cases i
    · change 0 < u ∧ u < 1
      exact ⟨hu0, by linarith [hu.2]⟩
    · change 0 < v ∧ v < 1
      exact ⟨hv0, by linarith [hv.2]⟩
    · change 0 < u * v ∧ u * v < 1
      exact ⟨mul_pos hu0 hv0, by linarith⟩
  · have hae : ∀ᵐ p ∂intervalLaw.prod intervalLaw, p ∈ J ×ˢ J := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Icc.prod measurableSet_Icc)).2
      filter_upwards [ae_intervalLaw] with u hu
      filter_upwards [ae_intervalLaw] with v hv
      exact ⟨hu, hv⟩
    rw [input, Measure.map_apply continuous_saddle.measurable hK.measurableSet.compl, preimage_compl]
    apply mem_ae_iff.mp
    exact hae.mono (fun p hp => mem_image_of_mem saddle hp)

private lemma continuous_fourier_phase {d : ℕ} (ξ : Space d) :
    Continuous (fun x : Space d => wave (∑ i, ξ i * x i)) := by
  apply continuous_wave.comp
  fun_prop

private lemma transform_input (ξ : Space 3) :
    transform input ξ = ∫ p, phase (ξ 0) (ξ 1) (ξ 2) p ∂intervalLaw.prod intervalLaw := by
  change (∫ x, wave (∑ i, ξ i * x i) ∂(intervalLaw.prod intervalLaw).map saddle) = _
  rw [integral_map continuous_saddle.measurable.aemeasurable
    (continuous_fourier_phase ξ).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with p
  simp [phase, Fin.sum_univ_three, saddle]

private def gap (x : Space 3) : ℝ :=
  2 + x 2 - x 0 * x 1

/-- The square supplies curvature in the transverse direction while preserving the level set
containing the saddle patch. -/
private def height (x : Space 3) : ℝ :=
  gap x ^ 2

private lemma contDiff_height : ContDiff ℝ ⊤ height := by
  unfold height gap
  fun_prop

private def coord (i : Fin 3) : Space 3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private lemma hasFDerivAt_coord (i : Fin 3) (x : Space 3) :
    HasFDerivAt (fun y : Space 3 => y i) (coord i) x :=
  (coord i).hasFDerivAt

private def gapDeriv (x : Space 3) : Space 3 →L[ℝ] ℝ :=
  coord 2 - (x 0 • coord 1 + x 1 • coord 0)

private lemma hasFDerivAt_gap (x : Space 3) : HasFDerivAt gap (gapDeriv x) x := by
  change HasFDerivAt (fun y : Space 3 => 2 + y 2 - y 0 * y 1) _ x
  simpa only [gapDeriv] using!
    (((hasFDerivAt_coord 2 x).const_add 2).sub
      ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)))

private def basisVec (i : Fin 3) : Space 3 :=
  Pi.single i 1

private def gapPartial (i : Fin 3) (x : Space 3) : ℝ :=
  basisVec i 2 - (x 0 * basisVec i 1 + x 1 * basisVec i 0)

private lemma gapDeriv_apply (x : Space 3) (i : Fin 3) :
    gapDeriv x (basisVec i) = gapPartial i x := by
  simp [gapDeriv, gapPartial, coord]

private lemma height_partial (x : Space 3) (i : Fin 3) :
    fderiv ℝ height x (basisVec i) = 2 * gap x * gapPartial i x := by
  change fderiv ℝ (fun y => gap y ^ 2) x (basisVec i) = _
  rw [((hasFDerivAt_gap x).pow 2).fderiv]
  simp [gapDeriv_apply]

private lemma hasFDerivAt_gapPartial (x : Space 3) (i : Fin 3) :
    HasFDerivAt (gapPartial i)
      (-(basisVec i 1 • coord 0 + basisVec i 0 • coord 1)) x := by
  exact (((hasFDerivAt_coord 0 x).mul_const (basisVec i 1)).add
    ((hasFDerivAt_coord 1 x).mul_const (basisVec i 0))).const_sub (basisVec i 2)

private lemma hess_height (x : Space 3) (i j : Fin 3) :
    hess height x i j =
      2 * gapPartial i x * gapPartial j x -
        2 * gap x * (basisVec i 1 * basisVec j 0 + basisVec i 0 * basisVec j 1) := by
  have h := (((hasFDerivAt_gap x).const_mul 2).mul (hasFDerivAt_gapPartial x i)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ height y (basisVec i)) x (basisVec j) = _
  simp_rw [height_partial]
  change fderiv ℝ ((fun y : Space 3 => 2 * gap y) * gapPartial i) x (basisVec j) = _
  rw [h]
  simp [coord, gapDeriv_apply]
  ring

private lemma det_hess_height (x : Space 3) :
    (hess height x).det = -8 * gap x ^ 2 := by
  rw [Matrix.det_fin_three]
  norm_num [hess_height, gapPartial, basisVec, Pi.single_apply, Fin.ext_iff]
  ring

private lemma det_hess_height_ne (x : Space 3) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (hess height x).det ≠ 0 := by
  have hmul : x 0 * x 1 ≤ 1 := mul_le_one₀ (hx 0).2 (hx 1).1 (hx 1).2
  have hgap : 0 < gap x := by unfold gap; linarith [(hx 2).1]
  rw [det_hess_height]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hgap.ne')

private lemma continuous_graph : Continuous (graph height) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [graph, Fin.snoc_last] using contDiff_height.continuous
  · simpa only [graph, Fin.snoc_castSucc] using
      (continuous_apply j : Continuous fun x : Space 3 => x j)

private lemma vertical_sum (t : ℝ) (x : Space 3) :
    (∑ i, (Pi.single (3 : Fin 4) t : Space 4) i * graph height x i) = t * height x := by
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · rw [Pi.single_eq_same, graph, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma height_saddle (p : ℝ × ℝ) : height (saddle p) = 4 := by
  change (2 + p.1 * p.2 - p.1 * p.2) ^ 2 = 4
  ring

private lemma vertical_transform (t : ℝ) :
    ‖transform (input.map (graph height)) (Pi.single (3 : Fin 4) t)‖ = 1 := by
  let ξ : Space 4 := Pi.single (3 : Fin 4) t
  have hφ := continuous_fourier_phase ξ
  have hφg : Continuous (fun x : Space 3 => wave (∑ i, ξ i * graph height x i)) :=
    hφ.comp continuous_graph
  change ‖∫ y, wave (∑ i, ξ i * y i) ∂input.map (graph height)‖ = 1
  rw [integral_map continuous_graph.measurable.aemeasurable hφ.aestronglyMeasurable]
  rw [input, integral_map continuous_saddle.measurable.aemeasurable hφg.aestronglyMeasurable]
  simp [ξ, vertical_sum, height_saddle]

end OMA.Mo383561

open OMA.Mo383561 OMA.S_mo_383561 in
theorem OMA.solution : type_of% @OMA.S_mo_383561.main := by
  refine ⟨input, height, inferInstance, input_support, contDiff_height, det_hess_height_ne, ?_,
    vertical_transform⟩
  refine ⟨20, by norm_num, fun ξ hξ => ?_⟩
  rw [transform_input]
  exact norm_integral_phase_decay ξ hξ
