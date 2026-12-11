import OMAStatements.S_mo_374533
open MeasureTheory Set
namespace OMAH
abbrev Sp := ℝ × (ℝ × ℝ)
lemma cov (f : Sp → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ x : Sp, f (l * x.1, x.2) = l⁻¹ * ∫ x, f x := by
  have hme : MeasurableEmbedding (fun x : Sp => (l * x.1, x.2)) := by
    have : (fun x : Sp => (l * x.1, x.2)) = (Homeomorph.prodCongr (Homeomorph.mulLeft₀ l hl.ne') (Homeomorph.refl _)) := rfl
    rw [this]; exact Homeomorph.measurableEmbedding _
  rw [← hme.integral_map]
  have hmap : Measure.map (fun x : Sp => (l * x.1, x.2)) (volume : Measure Sp)
      = ENNReal.ofReal |l⁻¹| • (volume : Measure Sp) := by
    rw [Measure.volume_eq_prod]
    have := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
      (f := fun a : ℝ => l * a) (g := id) (measurable_const_mul l) measurable_id
    simp only [Measure.map_id, Real.map_volume_mul_left hl.ne', Measure.prod_smul_left] at this
    rw [this]; rfl
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hl), smul_eq_mul]

lemma linL (l : ℝ) : ∃ L : Sp →L[ℝ] Sp, ∀ x : Sp, L x = (l * x.1, x.2) :=
  ⟨(ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) l).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)), fun x => by simp [mul_comm]⟩

open scoped ContDiff in
lemma integ (u : Sp → ℝ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (OMA.S_mo_374533.gradientSq u) ∧ Integrable (fun x => |u x| ^ 6) := by
  have hf : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  constructor
  · apply Continuous.integrable_of_hasCompactSupport
    · unfold OMA.S_mo_374533.gradientSq
      fun_prop
    · refine (hc.fderiv (𝕜 := ℝ)).mono' (fun x hx => subset_tsupport _ ?_)
      intro h
      apply hx
      simp [OMA.S_mo_374533.gradientSq, h]
  · apply Continuous.integrable_of_hasCompactSupport
    · exact (hu.continuous.abs.pow 6)
    · exact hc.comp_left (g := fun t : ℝ => |t| ^ 6) (by simp)

end OMAH

open MeasureTheory Set OMAH in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_374533.main := by
  intro C
  let φ : ContDiffBump (0 : Sp) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφd : Differentiable ℝ φ := (φ.contDiff (n := 1)).differentiable (by norm_num)
  have hφf : Continuous (fderiv ℝ φ) := (φ.contDiff (n := ⊤)).continuous_fderiv (by simp)
  set g1 : Sp → ℝ := fun y => (fderiv ℝ φ y (1, 0, 0)) ^ 2 with hg1
  have g1c : Continuous g1 := by fun_prop
  have g1s : HasCompactSupport g1 :=
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Sp →L[ℝ] ℝ => (T (1, 0, 0)) ^ 2) (by simp)
  have hne : ∃ y, g1 y ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : ∀ y, fderiv ℝ φ y (1, 0, 0) = 0 := fun y => by
      have := hcon y; simp only [hg1] at this; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    let h : ℝ → ℝ := fun t => φ (t, (0, 0))
    have hd : ∀ t, HasDerivAt h (fderiv ℝ φ (t, (0, 0)) (1, 0, 0)) t := by
      intro t
      have hp : HasDerivAt (fun t : ℝ => ((t, (0:ℝ), (0:ℝ)) : Sp)) ((1, 0, 0) : Sp) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
      have := (hφd (t, (0,0))).hasFDerivAt.comp_hasDerivAt t hp
      exact this
    have hconst := is_const_of_deriv_eq_zero (f := h) (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv, h0])
    have e1 : h 0 = 1 := φ.one_of_mem_closedBall (by simp [φ])
    have e2 : h 3 = 0 := by
      show φ ((3:ℝ), ((0:ℝ), (0:ℝ))) = 0
      have : (((3:ℝ), ((0:ℝ), (0:ℝ))) : Sp) ∉ Function.support (⇑φ) := by
        rw [φ.support_eq]
        simp [φ, Prod.norm_def]
        norm_num
      exact Function.notMem_support.1 this
    have := hconst 0 3
    rw [e1, e2] at this
    norm_num at this
  obtain ⟨y0, hy0⟩ := hne
  have E1pos : 0 < ∫ y, g1 y :=
    g1c.integral_pos_of_hasCompactSupport_nonneg_nonzero g1s (fun y => sq_nonneg _) hy0
  set E1 := ∫ y, g1 y
  set M := ∫ y, |φ y| ^ 6
  have M0 : 0 ≤ M := integral_nonneg (fun y => by positivity)
  set l : ℝ := |C| * M / E1 ^ 3 + 1 with hl
  have hl1 : 1 ≤ l := by
    have : 0 ≤ |C| * M / E1 ^ 3 := by positivity
    linarith
  have hl0 : 0 < l := by linarith
  obtain ⟨L, hL⟩ := linL l
  let u : Sp → ℝ := fun x => φ (L x)
  have hu : ContDiff ℝ ∞ u := φ.contDiff.comp L.contDiff
  have key : ∀ x : Sp, ‖L x‖ ≤ 2 → x ∈ Metric.closedBall (0 : Sp) 2 := by
    intro x hx
    rw [hL] at hx
    obtain ⟨a, b, c⟩ := x
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_of_pos hl0] at hx
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨?_, hx.2⟩
    nlinarith [abs_nonneg a, hx.1]
  have hts : tsupport u ⊆ Metric.closedBall (0 : Sp) 2 := by
    intro x hx
    have := tsupport_comp_subset_preimage (⇑φ) L.continuous hx
    simp only [mem_preimage, φ.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at this
    exact key x this
  have hcs : HasCompactSupport u :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) (isClosed_tsupport _) hts
  have hbox : tsupport u ⊆ OMA.S_mo_374533.box := by
    refine hts.trans ?_
    intro x hx
    obtain ⟨a, b, c⟩ := x
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
    simp only [OMA.S_mo_374533.box, mem_prod, mem_Ioo]
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      first | linarith [neg_abs_le a, le_abs_self a] | linarith [neg_abs_le b, le_abs_self b] | linarith [neg_abs_le c, le_abs_self c]
  obtain ⟨hi1, hi2⟩ := integ u hu hcs
  refine ⟨u, ⟨hu, hcs, hbox⟩, hi1, hi2, ?_⟩
  have hmass : OMA.S_mo_374533.massSix u = l⁻¹ * M := by
    unfold OMA.S_mo_374533.massSix
    simp only [u, hL]
    exact cov (fun y => |φ y| ^ 6) hl0
  have hfd : ∀ x v, fderiv ℝ u x v = fderiv ℝ φ (L x) (L v) := by
    intro x v
    have : HasFDerivAt u ((fderiv ℝ φ (L x)).comp L) x :=
      (hφd (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [this.fderiv]; rfl
  have hpt : ∀ x, l ^ 2 * g1 (l * x.1, x.2) ≤ OMA.S_mo_374533.gradientSq u x := by
    intro x
    unfold OMA.S_mo_374533.gradientSq
    rw [hfd, hfd, hfd, hL, hL, hL]
    have : ((l * (1:ℝ), ((0:ℝ), (0:ℝ))) : Sp) = l • ((1, 0, 0) : Sp) := by simp
    rw [this, map_smul, smul_eq_mul, ← hL]
    simp only [hg1, mul_zero]
    nlinarith [sq_nonneg (fderiv ℝ φ (L x) (0, 1, 0)), sq_nonneg (fderiv ℝ φ (L x) (0, 0, 1))]
  have hen : l * E1 ≤ OMA.S_mo_374533.energy u := by
    unfold OMA.S_mo_374533.energy
    have h1 : ∫ x : Sp, l ^ 2 * g1 (l * x.1, x.2) = l * E1 := by
      rw [integral_const_mul, cov g1 hl0]
      change l ^ 2 * (l⁻¹ * E1) = l * E1
      field_simp
    rw [← h1]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => by positivity)) hi1
      (Filter.Eventually.of_forall hpt)
  rw [hmass]
  have hlE : 0 < l * E1 := by positivity
  have hc1 : C * (l⁻¹ * M) ≤ |C| * M := by
    have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
    have : 0 < l⁻¹ := inv_pos.2 hl0
    calc C * (l⁻¹ * M) ≤ |C| * (l⁻¹ * M) := by
          apply mul_le_mul_of_nonneg_right (le_abs_self C); positivity
      _ ≤ |C| * (1 * M) := by gcongr
      _ = |C| * M := by ring
  have hc2 : |C| * M < l * E1 ^ 3 := by
    rw [hl, add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [pow_pos E1pos 3]
  have hc3 : l * E1 ^ 3 ≤ (l * E1) ^ 3 := by
    rw [mul_pow]
    have : l ≤ l ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hl0.le (sub_nonneg.2 hl1)) (by linarith : (0:ℝ) ≤ l + 1)]
    gcongr
  have hc4 : (l * E1) ^ 3 ≤ OMA.S_mo_374533.energy u ^ 3 := by gcongr
  linarith
