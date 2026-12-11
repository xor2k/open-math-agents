import OMAStatements.S_mo_391529

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
open OMA.S_mo_391529

namespace OMA.GreenProof

private theorem changedApply {n d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (a : ℝ≥0) {A : Set (E n)} (hA : MeasurableSet A) :
    changedHausdorff e d a A = hausdorff V d a (e '' A) := by
  rw [changedHausdorff, Measure.map_apply e.symm.continuous.measurable hA]
  rw [e.image_eq_preimage_symm]

private theorem hausdorffImageLe {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (d : ℕ) (a : ℝ≥0) (A : Set X) :
    hausdorff Y d a (f '' A) ≤ (K ^ d : ℝ≥0) * (hausdorff X d a A) := by
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity) A
  rw [ENNReal.rpow_natCast] at h
  simpa only [hausdorff, Measure.coe_nnreal_smul_apply, ENNReal.coe_pow,
    mul_left_comm (↑a : ℝ≥0∞)] using (show (↑a : ℝ≥0∞) * _ ≤ (↑a : ℝ≥0∞) * _ from mul_le_mul_of_nonneg_left h zero_le)

private theorem boundaryBounds {n d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (b : ℝ≥0) (Γ : Set (E n)) :
    ∃ k l : ℝ≥0, (changedHausdorff e d b).restrict Γ ≤ k • (hausdorff (E n) d b).restrict Γ ∧
      (hausdorff (E n) d b).restrict Γ ≤ l • (changedHausdorff e d b).restrict Γ := by
  refine ⟨‖e.toContinuousLinearMap‖₊ ^ d, ‖e.symm.toContinuousLinearMap‖₊ ^ d, ?_, ?_⟩
  · rw [← Measure.restrict_smul]
    apply Measure.restrict_mono subset_rfl
    refine Measure.le_iff.2 fun A hA => ?_
    rw [changedApply e b hA, Measure.coe_nnreal_smul_apply]
    exact hausdorffImageLe e.lipschitz d b A
  · rw [← Measure.restrict_smul]
    apply Measure.restrict_mono subset_rfl
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.coe_nnreal_smul_apply, changedApply e b hA]
    simpa only [← image_comp, Function.comp_def, e.symm_apply_apply, image_id'] using
      hausdorffImageLe e.symm.lipschitz d b (e '' A)

private theorem volumeScale {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (a : ℝ≥0) :
    ∃ c : ℝ≥0, 0 < c ∧ changedHausdorff e n a = c • hausdorff (E n) n a := by
  let : FiniteDimensional ℝ V := e.toLinearEquiv.finiteDimensional
  have hd : Module.finrank ℝ V = n := e.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let η : Measure V := μH[(n : ℝ)]
  let ξ : Measure (E n) := μH[(n : ℝ)]
  let : η.IsAddHaarMeasure := by
    dsimp [η]
    rw [← hd]
    exact isAddHaarMeasure_hausdorffMeasure
  let : ξ.IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := E n))
  let : (η.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map η
  let c := Measure.addHaarScalarFactor (η.map e.symm) ξ
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have heq : η.map e.symm = c • ξ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c, hc, ?_⟩
  change (a • η).map e.symm = c • (a • ξ)
  rw [Measure.map_smul, heq, smul_comm a c]

private theorem green : GreenTransport := by
  intro n V _ _ _ _ e a b _ _ Ω normal
  dsimp only
  intro hσ hGreen
  let μ₀ := (hausdorff (E (n + 1)) (n + 1) a).restrict Ω
  let μ := (changedHausdorff e (n + 1) a).restrict Ω
  let ν₀ := (hausdorff (E (n + 1)) n b).restrict (frontier Ω)
  let ν := (changedHausdorff e n b).restrict (frontier Ω)
  change SigmaFinite ν₀ at hσ
  obtain ⟨c, hc, heq⟩ := volumeScale e a
  have hμ : μ = c • μ₀ := by
    change (changedHausdorff e (n + 1) a).restrict Ω = _
    rw [heq, Measure.restrict_smul]
  obtain ⟨k, l, hk, hl⟩ := boundaryBounds (d := n) e b (frontier Ω)
  change ν ≤ (k : ℝ≥0∞) • ν₀ at hk
  change ν₀ ≤ (l : ℝ≥0∞) • ν at hl
  have hν₀ : ν₀ ≪ ν := Measure.absolutelyContinuous_of_le_smul hl
  have hν : ν ≪ ν₀ := Measure.absolutelyContinuous_of_le_smul hk
  change ν ≤ k • ν₀ at hk
  let : SigmaFinite ν₀ := hσ
  let : SigmaFinite ν := Measure.sigmaFinite_of_le _ hk
  have htop := Measure.rnDeriv_lt_top ν₀ ν
  let w := fun x => (c : ℝ) * (ν₀.rnDeriv ν x).toReal
  refine ⟨c, hc, hμ, hν₀, hν, ?_, ?_⟩
  · change ∀ᵐ x ∂ν, 0 < w x
    filter_upwards [Measure.rnDeriv_pos' hν, htop] with x hx hxt
    exact mul_pos (by exact_mod_cast hc) (ENNReal.toReal_pos hx.ne' hxt.ne)
  · intro f g hf hg
    let B := fun x => f x * inner ℝ (grad (closure Ω) g x) (normal x)
    have hB : (∫ x, f x * inner ℝ (grad (closure Ω) g x) (w x • normal x) ∂ν) =
        (c : ℝ) * (∫ x, B x ∂ν₀) := by
      have h := integral_withDensity_eq_integral_toReal_smul₀
        (Measure.measurable_rnDeriv ν₀ ν).aemeasurable htop B
      rw [Measure.withDensity_rnDeriv_eq ν₀ ν hν₀] at h
      rw [h, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [w, B, real_inner_smul_right, smul_eq_mul]
      ring
    change (∫ x, inner ℝ (grad (closure Ω) f x) (grad (closure Ω) g x) ∂μ) =
      (∫ x, f x * inner ℝ (grad (closure Ω) g x) (w x • normal x) ∂ν) -
        (∫ x, f x * laplacian (closure Ω) g x ∂μ)
    rw [hμ, hB]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub]
    congr 1
    exact hGreen f g hf hg

private theorem diskDilationApply (x : E 2) : diskDilation x = (2 : ℝ) • x := rfl

private theorem diskDilationSymmApply (x : E 2) :
    diskDilation.symm x = (1 / 2 : ℝ) • x := by
  apply diskDilation.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, diskDilationApply, smul_smul]
  norm_num

private theorem diskScale (d : ℕ) (a : ℝ≥0) :
    changedHausdorff diskDilation d a = ((2 : ℝ≥0) ^ d) • hausdorff (E 2) d a := by
  have h₁ : LipschitzWith 2 diskDilation := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [diskDilationApply, dist_eq_norm, ← smul_sub, norm_smul]
  have h₂ : LipschitzWith (1 / 2) diskDilation.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [diskDilationSymmApply, diskDilationSymmApply, dist_eq_norm, ← smul_sub, norm_smul]
    norm_num [dist_eq_norm]
  ext A hA
  rw [changedApply diskDilation a hA, Measure.coe_nnreal_smul_apply]
  apply le_antisymm (hausdorffImageLe h₁ d a A)
  have h := hausdorffImageLe h₂ d a (diskDilation '' A)
  rw [← image_comp] at h
  have he : (diskDilation.symm : E 2 → E 2) ∘ diskDilation = id := by
    funext x
    exact diskDilation.symm_apply_apply x
  rw [he, image_id] at h
  calc
    (↑((2 : ℝ≥0) ^ d) : ℝ≥0∞) * hausdorff (E 2) d a A ≤
        (↑((2 : ℝ≥0) ^ d) : ℝ≥0∞) *
          ((↑((1 / 2 : ℝ≥0) ^ d) : ℝ≥0∞) * hausdorff (E 2) d a (diskDilation '' A)) :=
      mul_le_mul_of_nonneg_left h zero_le
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.coe_mul, ← mul_pow]
      norm_num

private theorem diskUnique : UniqueDiffOn ℝ (closure unitDisk) := by
  rw [unitDisk, closure_ball _ one_ne_zero]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, Metric.mem_ball_self zero_lt_one⟩

private theorem diskSmooth : ContDiff ℝ ∞ diskQuadratic := by
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

private theorem diskGrad {x : E 2} (hx : x ∈ closure unitDisk) :
    grad (closure unitDisk) diskQuadratic x = x := by
  have hd : HasFDerivAt diskQuadratic (innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
    simp only [id_eq, ContinuousLinearMap.comp_id] at h
    let L : E 2 →L[ℝ] ℝ := innerSL ℝ x
    change HasFDerivAt diskQuadratic ((1 / 2 : ℝ) • (2 : ℕ) • L) x at h
    rwa [two_nsmul, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul] at h
  have hf := hd.hasFDerivWithinAt.fderivWithin (diskUnique x hx)
  ext i
  change fderivWithin ℝ diskQuadratic (closure unitDisk) x (EuclideanSpace.single i 1) = x i
  rw [hf, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

private theorem diskLap {x : E 2} (hx : x ∈ closure unitDisk) :
    laplacian (closure unitDisk) diskQuadratic x = 2 := by
  have hEq : EqOn (grad (closure unitDisk) diskQuadratic) id (closure unitDisk) :=
    fun _ hx => diskGrad hx
  rw [laplacian, fderivWithin_congr' hEq hx,
    (hasFDerivAt_id x).hasFDerivWithinAt.fderivWithin (diskUnique x hx)]
  simp

private theorem diskBulk (a : ℝ≥0) (ha : 0 < a) :
    0 < ∫ x, laplacian (closure unitDisk) diskQuadratic x
      ∂(hausdorff (E 2) 2 a).restrict unitDisk := by
  let ξ : Measure (E 2) := μH[((2 : ℕ) : ℝ)]
  let : ξ.IsAddHaarMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := E 2))
  let μ₀ := (hausdorff (E 2) 2 a).restrict unitDisk
  have hpos : 0 < ξ unitDisk := Metric.measure_ball_pos ξ 0 zero_lt_one
  have hfin : ξ unitDisk < (∞ : ℝ≥0∞) := measure_ball_lt_top
  have hm : μ₀ univ = (a : ℝ≥0∞) * ξ unitDisk := by
    change (a • ξ).restrict unitDisk univ = _
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.coe_nnreal_smul_apply]
  have hconst : (∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀) =
      ∫ _ : E 2, (2 : ℝ) ∂μ₀ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := hausdorff (E 2) 2 a)
      Metric.isOpen_ball.measurableSet] with x hx
    exact diskLap (subset_closure hx)
  change 0 < ∫ x, laplacian (closure unitDisk) diskQuadratic x ∂μ₀
  rw [hconst, integral_const, measureReal_def, hm, smul_eq_mul]
  have hp : (a : ℝ≥0∞) * ξ unitDisk ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.mpr ha.ne') hpos.ne'
  have ht : (a : ℝ≥0∞) * ξ unitDisk < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  exact mul_pos (ENNReal.toReal_pos hp ht.ne) (by norm_num)

private theorem diskObstruction : UnitDiskFluxObstruction := by
  refine ⟨diskSmooth, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, diskGrad (frontier_subset_closure hx)⟩
    rw [unitDisk, frontier_ball _ one_ne_zero] at hx
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  · intro a b ha _
    let s := closure unitDisk
    let Γ := frontier unitDisk
    let μ₀ := (hausdorff (E 2) 2 a).restrict unitDisk
    let ν₀ := (hausdorff (E 2) 1 b).restrict Γ
    let μ := (changedHausdorff diskDilation 2 a).restrict unitDisk
    let ν := (changedHausdorff diskDilation 1 b).restrict Γ
    let gradientTerm := fun (ρ : Measure (E 2)) => ∫ x, inner ℝ (grad s (fun _ => 1) x) (grad s diskQuadratic x) ∂ρ
    let bulk := fun (ρ : Measure (E 2)) => ∫ x, laplacian s diskQuadratic x ∂ρ
    let flux := fun (ρ : Measure (E 2)) => ∫ x, inner ℝ (grad s diskQuadratic x) x ∂ρ
    change μ = (4 : ℝ≥0) • μ₀ ∧ ν = (2 : ℝ≥0) • ν₀ ∧
      0 < bulk μ₀ ∧ (gradientTerm μ₀ = flux ν₀ - bulk μ₀ →
        gradientTerm μ ≠ flux ν - bulk μ)
    have hμ : μ = (4 : ℝ≥0) • μ₀ := by
      dsimp [μ, μ₀]
      rw [diskScale, Measure.restrict_smul]
      norm_num
    have hν : ν = (2 : ℝ≥0) • ν₀ := by
      dsimp [ν, ν₀]
      rw [diskScale, Measure.restrict_smul, pow_one]
    have hzero (ρ : Measure (E 2)) : gradientTerm ρ = 0 := by
      have hz (x : E 2) : grad s (fun _ => 1) x = 0 := by
        ext i
        change fderivWithin ℝ (fun _ : E 2 => (1 : ℝ)) s x (EuclideanSpace.single i 1) = 0
        rw [fderivWithin_const_apply]
        rfl
      simp [gradientTerm, hz]
    have hbulk : 0 < bulk μ₀ := diskBulk a ha
    have hbulkμ : bulk μ = 4 * bulk μ₀ := by
      rw [hμ]
      simp [bulk, integral_smul_nnreal_measure, NNReal.smul_def]
    have hfluxν : flux ν = 2 * flux ν₀ := by
      rw [hν]
      simp [flux, integral_smul_nnreal_measure, NNReal.smul_def]
    refine ⟨hμ, hν, hbulk, ?_⟩
    intro hGreen hBad
    rw [hzero] at hGreen
    rw [hzero, hbulkμ, hfluxν] at hBad
    linarith

end OMA.GreenProof

theorem OMA.solution : type_of% @OMA.S_mo_391529.main :=
  ⟨OMA.GreenProof.green, OMA.GreenProof.diskObstruction⟩
