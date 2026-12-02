import OMAStatements.S_mo_145067

/-!
The interval indicator gives the boundary jump considered in the MathOverflow question.
At time `r ^ 2`, integrating the kernel over an inner interval of radius `r` bounds the
solution below on an adjacent exterior interval of the same radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace OMA.S_mo_145067

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def interval : Set Line := closedBall 0 1

private noncomputable def datum : Line → ℝ := interval.indicator (fun _ => 1)

private theorem datum_support : essentialSupport datum = interval := by
  have hnonzero : {x | datum x ≠ 0} = interval := by
    ext x
    by_cases hx : x ∈ interval <;> simp [datum, hx]
  rw [essentialSupport, hnonzero]
  apply Subset.antisymm
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (isClosed_closedBall.closure_eq.subset))
  · have hb : ball (0 : Line) 1 ⊆ ((volume : Measure Line).restrict interval).support := by
      intro x hx
      apply Measure.interior_inter_support
      exact ⟨interior_maximal ball_subset_closedBall isOpen_ball hx,
        by rw [Measure.support_eq_univ]; trivial⟩
    calc
      interval = closure (ball (0 : Line) 1) := (closure_ball _ one_ne_zero).symm
      _ ⊆ _ := closure_minimal hb Measure.isClosed_support

private theorem volume_ball_line (x : Line) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal r * volume (ball (0 : Line) 1) := by
  simpa only [finrank_euclideanSpace_fin, pow_one] using
    Measure.addHaar_ball_of_pos (volume : Measure Line) x hr

private noncomputable def kernelConstant : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-4)

private theorem kernelConstant_pos : 0 < kernelConstant := by
  unfold kernelConstant
  positivity

private theorem heatKernel_nonneg (t : Ioi (0 : ℝ)) (z : Line) : 0 ≤ heatKernel t z := by
  have ht : 0 < (t : ℝ) := t.property
  unfold heatKernel
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
    (Real.exp_pos _).le

private theorem kernel_lower {r : ℝ} (hr : 0 < r) {z : Line} (hz : ‖z‖ ≤ 4 * r) :
    kernelConstant / r ≤ heatKernel ⟨r ^ 2, sq_pos_of_pos hr⟩ z := by
  have hexp : Real.exp (-4) ≤ Real.exp (-(‖z‖ ^ 2) / (4 * r ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 4 * r ^ 2)).mpr
    have hsq : ‖z‖ ^ 2 ≤ (4 * r) ^ 2 := by gcongr
    nlinarith only [hsq]
  have hroot : Real.rpow (4 * Real.pi * r ^ 2) ((1 : ℝ) / 2) =
      Real.sqrt (4 * Real.pi * r ^ 2) := (Real.sqrt_eq_rpow _).symm
  simp only [heatKernel, Nat.cast_one]
  rw [hroot, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
    Real.sqrt_sq hr.le, mul_inv]
  calc
    kernelConstant / r = (Real.sqrt (4 * Real.pi))⁻¹ * r⁻¹ * Real.exp (-4) := by
      unfold kernelConstant
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

private noncomputable def pointwiseConstant : ℝ :=
  (volume (ball (0 : Line) 1)).toReal * kernelConstant

private theorem pointwiseConstant_pos : 0 < pointwiseConstant := by
  unfold pointwiseConstant
  exact mul_pos (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne) kernelConstant_pos

private theorem evolution_lower {r : ℝ} (hr : 0 < r) (x a : Line)
    (ha : ball a r ⊆ interval) (hnear : ∀ y ∈ ball a r, ‖x - y‖ ≤ 4 * r) :
    pointwiseConstant ≤ heatEvolution datum ⟨r ^ 2, sq_pos_of_pos hr⟩ x := by
  let t : Ioi (0 : ℝ) := ⟨r ^ 2, sq_pos_of_pos hr⟩
  let g : Line → ℝ := fun y => heatKernel t (x - y)
  have hg : Continuous g := by
    unfold g heatKernel
    fun_prop
  have hE : MeasurableSet interval := isClosed_closedBall.measurableSet
  have hint : IntegrableOn g interval volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hconst : IntegrableOn (fun _ : Line => kernelConstant / r) (ball a r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have heq : heatEvolution datum t x = ∫ y in interval, g y ∂volume := by
    rw [heatEvolution, convolution_mul_swap, ← integral_indicator hE]
    congr 1
    funext y
    by_cases hy : y ∈ interval <;> simp [datum, g, hy]
  change pointwiseConstant ≤ heatEvolution datum t x
  rw [heq]
  calc
    pointwiseConstant = ∫ _ in ball a r, kernelConstant / r ∂volume := by
      rw [setIntegral_const, measureReal_def, volume_ball_line a hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hr.le, smul_eq_mul, pointwiseConstant]
      field_simp [hr.ne']
    _ ≤ ∫ y in ball a r, g y ∂volume :=
      setIntegral_mono_on hconst (hint.mono_set ha) measurableSet_ball
        (fun y hy => kernel_lower hr (hnear y hy))
    _ ≤ ∫ y in interval, g y ∂volume :=
      setIntegral_mono_set hint (Eventually.of_forall fun y => heatKernel_nonneg t (x - y))
        (Eventually.of_forall ha)

private noncomputable def normConstant : ℝ≥0∞ :=
  ENNReal.ofReal pointwiseConstant * volume (ball (0 : Line) 1) ^ ((1 : ℝ) / 2)

private theorem normConstant_pos : 0 < normConstant := by
  unfold normConstant
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr pointwiseConstant_pos,
    ENNReal.rpow_pos (measure_ball_pos volume _ zero_lt_one) measure_ball_lt_top.ne⟩

/-- At time `r ^ 2`, an exterior interval of radius `r` has a uniform positive lower bound. -/
private theorem exterior_norm_lower {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    normConstant * (ENNReal.ofReal r) ^ ((1 : ℝ) / 2) ≤
      eLpNorm (heatEvolution datum ⟨r ^ 2, sq_pos_of_pos hr⟩) (ENNReal.ofReal 2)
        (volume.restrict intervalᶜ) := by
  let v : Line := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  let a : Line := (1 - r) • v
  let b : Line := (1 + r) • v
  let t : Ioi (0 : ℝ) := ⟨r ^ 2, sq_pos_of_pos hr⟩
  have hb : dist b 0 = 1 + r := by
    rw [dist_zero_right, show b = (1 + r) • v from rfl, norm_smul, hv,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hab : dist b a = 2 * r := by
    change ‖(1 + r) • v - (1 - r) • v‖ = 2 * r
    rw [← sub_smul, show 1 + r - (1 - r) = 2 * r by ring, norm_smul, hv,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hout : ball b r ⊆ intervalᶜ := by
    intro x hx
    change dist x b < r at hx
    change ¬dist x 0 ≤ 1
    have h := dist_triangle b x (0 : Line)
    rw [hb, dist_comm b x] at h
    linarith
  have ha : dist a 0 = 1 - r := by
    rw [dist_zero_right, show a = (1 - r) • v from rfl, norm_smul, hv,
      Real.norm_of_nonneg (sub_nonneg.mpr hr₁), mul_one]
  have hin : ball a r ⊆ interval := by
    intro y hy
    change dist y a < r at hy
    change dist y 0 ≤ 1
    have h := dist_triangle y a 0
    rw [ha] at h
    linarith
  have hpoint : ∀ x ∈ ball b r, pointwiseConstant ≤ heatEvolution datum t x := by
    intro x hx
    apply evolution_lower hr x a hin
    intro y hy
    have h := dist_triangle4 x b a y
    rw [hab, dist_comm a y, dist_eq_norm x y] at h
    change dist x b < r at hx
    change dist y a < r at hy
    linarith
  calc
    normConstant * (ENNReal.ofReal r) ^ ((1 : ℝ) / 2) =
        eLpNorm (fun _ : Line => pointwiseConstant) (ENNReal.ofReal 2)
          (volume.restrict (ball b r)) := by
      rw [eLpNorm_const' _ (by norm_num) ENNReal.ofReal_ne_top,
        Real.enorm_of_nonneg pointwiseConstant_pos.le, Measure.restrict_apply_univ,
        volume_ball_line b hr, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), normConstant]
      ac_rfl
    _ ≤ eLpNorm (heatEvolution datum t) (ENNReal.ofReal 2) (volume.restrict (ball b r)) := by
      apply eLpNorm_mono_ae_real
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg pointwiseConstant_pos.le]
      exact hpoint x hx
    _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hout le_rfl)

end OMA.S_mo_145067

open OMA.S_mo_145067 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145067.main) := by
  intro h
  have hclosed : IsClosed interval := isClosed_closedBall
  have hfinite : volume interval < ∞ := measure_closedBall_lt_top
  have hLp (p : ℝ≥0∞) : MemLp datum p volume :=
    memLp_indicator_const p hclosed.measurableSet 1 (Or.inr hfinite.ne)
  have hnonnegative : ∀ᵐ x ∂volume, 0 ≤ datum x := by
    filter_upwards with x
    by_cases hx : x ∈ interval <;> simp [datum, hx]
  have hlim := h 1 (by decide) interval hclosed (measure_closedBall_pos volume _ zero_lt_one)
    hfinite datum hnonnegative 2 (by norm_num) (hLp 1) (hLp _) datum_support
  have hsmall := (tendsto_order.mp hlim).2 normConstant normConstant_pos
  rw [Filter.eventually_comap] at hsmall
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  change 0 < ε at hε
  let r := min (ε / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hrsq : r ^ 2 ≤ r := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hr₁ hr.le
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  let t : Ioi (0 : ℝ) := ⟨r ^ 2, sq_pos_of_pos hr⟩
  have hupper := hεsub (show r ^ 2 ∈ Ioo (0 : ℝ) ε from
    ⟨sq_pos_of_pos hr, hrsq.trans_lt hrε⟩) t rfl
  have hrpow : ENNReal.ofReal (r ^ 2) ≤ (ENNReal.ofReal r) ^ ((1 : ℝ) / 2) := calc
    ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hrsq
    _ = (ENNReal.ofReal r) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge
      (by simpa using ENNReal.ofReal_le_ofReal hr₁) (by norm_num)
  apply (not_lt_of_ge _ hupper)
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  calc
    normConstant * ENNReal.ofReal (r ^ 2) ≤
        normConstant * (ENNReal.ofReal r) ^ ((1 : ℝ) / 2) := by gcongr
    _ ≤ _ := exterior_norm_lower hr hr₁
