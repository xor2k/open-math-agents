import OMAStatements.S_mo_151087

open OMA.S_mo_151087
open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

private def radialBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) : Set E :=
  {x | ‖x‖ ^ 3 - ‖x‖ ≤ f x / 4}

private lemma radialBody_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) : IsClosed (radialBody f) := by
  apply isClosed_le <;> fun_prop

private lemma smul_mem_radialBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    t • u ∈ radialBody f ↔ t ^ 2 ≤ 1 + f u / 4 := by
  change ‖t • u‖ ^ 3 - ‖t • u‖ ≤ f (t • u) / 4 ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one, map_smul, smul_eq_mul]
  have h : t ^ 3 - t - t * f u / 4 = t * (t ^ 2 - (1 + f u / 4)) := by ring
  rw [← sub_nonpos, h]
  exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h ht),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h)⟩

private def coordinate : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

private lemma coordinate_bound (x : E3) : |coordinate x| ≤ ‖x‖ :=
  PiLp.norm_apply_le x 0

private lemma small_mem (x : E3) (hx : ‖x‖ ≤ 2 / 3) : x ∈ radialBody coordinate := by
  change ‖x‖ ^ 3 - ‖x‖ ≤ coordinate x / 4
  have h₁ := (abs_le.mp (coordinate_bound x)).1
  have h₂ : ‖x‖ ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by gcongr
  nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr h₂)]

private lemma body_compact : IsCompact (radialBody coordinate) := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset (radialBody_closed _) ?_
  intro x hx
  change ‖x‖ ^ 3 - ‖x‖ ≤ coordinate x / 4 at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have h₁ := (abs_le.mp (coordinate_bound x)).2
  have h₂ : 4 ≤ ‖x‖ ^ 2 := by nlinarith
  nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr h₂)]

private def cubic (t : ℝ) := t ^ 3 - t

private lemma cubic_mono : MonotoneOn cubic (Ici (2 / 3)) := by
  intro x hx y hy hxy
  change 2 / 3 ≤ x at hx
  change 2 / 3 ≤ y at hy
  have h₂ : 0 ≤ y ^ 2 + y * x + x ^ 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      sq_nonneg (x - 2 / 3), sq_nonneg (y - 2 / 3)]
  have he : cubic y - cubic x = (y - x) * (y ^ 2 + y * x + x ^ 2 - 1) := by
    unfold cubic
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy) h₂]

private lemma body_convex : Convex ℝ (radialBody coordinate) := by
  have hmem (x : E3) : x ∈ radialBody coordinate ↔
      cubic (max (2 / 3) ‖x‖) ≤ coordinate x / 4 := by
    by_cases h : ‖x‖ ≤ 2 / 3
    · rw [max_eq_left h]
      have h₁ := (abs_le.mp (coordinate_bound x)).1
      exact iff_of_true (small_mem x h) (by unfold cubic; nlinarith)
    · rw [max_eq_right (le_of_not_ge h)]
      rfl
  intro x hx y hy a b ha hb hab
  rw [hmem] at hx hy ⊢
  let X := max (2 / 3) ‖x‖
  let Y := max (2 / 3) ‖y‖
  have hX : 2 / 3 ≤ X := le_max_left _ _
  have hY : 2 / 3 ≤ Y := le_max_left _ _
  have havg : 2 / 3 ≤ a * X + b * Y := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hX), mul_nonneg hb (sub_nonneg.mpr hY)]
  have hnorm : ‖a • x + b • y‖ ≤ a * X + b * Y := by
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg, ha, hb]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  have hcub := cubic_mono (le_max_left (2 / 3) ‖a • x + b • y‖) havg (max_le havg hnorm)
  have hpow := (convexOn_pow (𝕜 := ℝ) 3).2
    (show X ∈ Ici (0 : ℝ) from le_trans (by norm_num) hX)
    (show Y ∈ Ici (0 : ℝ) from le_trans (by norm_num) hY) ha hb hab
  simp only [smul_eq_mul] at hpow
  calc
    _ ≤ cubic (a * X + b * Y) := hcub
    _ ≤ a * cubic X + b * cubic Y := by unfold cubic; nlinarith only [hpow]
    _ ≤ a * (coordinate x / 4) + b * (coordinate y / 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]; ring

private lemma endpoint_on_sphere {c : E3} {r : ℝ}
    (hball : radialBody coordinate = closedBall c r)
    {u : E3} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) (he : t ^ 2 = 1 + coordinate u / 4) :
    ‖t • u - c‖ = r := by
  have hmem := (smul_mem_radialBody coordinate hu ht).2 he.le
  rw [hball, mem_closedBall, dist_eq_norm] at hmem
  apply le_antisymm hmem
  by_contra! h
  let δ := (r - ‖t • u - c‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hadd : (t + δ) • u - c = (t • u - c) + δ • u := by rw [add_smul]; abel
  have hdist : ‖(t + δ) • u - c‖ ≤ r := by
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    linarith
  have hbody : (t + δ) • u ∈ radialBody coordinate := by
    rwa [hball, mem_closedBall, dist_eq_norm]
  have hle := (smul_mem_radialBody coordinate hu (add_pos ht hδ)).mp hbody
  nlinarith [mul_pos ht hδ, sq_nonneg δ]

private lemma chord_product {c : E3} {r : ℝ}
    (hball : radialBody coordinate = closedBall c r)
    {u : E3} (hu : ‖u‖ = 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (htsq : t ^ 2 = 1 + coordinate u / 4) (hssq : s ^ 2 = 1 - coordinate u / 4) :
    t * s = r ^ 2 - ‖c‖ ^ 2 := by
  have htend := congrArg (fun z : ℝ ↦ z ^ 2) (endpoint_on_sphere hball hu ht htsq)
  have hsend := congrArg (fun z : ℝ ↦ z ^ 2)
    (endpoint_on_sphere hball (u := -u) (by simpa) hs
      (by rw [map_neg, neg_div, ← sub_eq_add_neg]; exact hssq))
  have dt : t ^ 2 - 2 * t * inner ℝ u c + ‖c‖ ^ 2 = r ^ 2 := by
    simpa [norm_sub_sq_real, norm_smul, hu, real_inner_smul_left, mul_assoc] using htend
  have ds : s ^ 2 + 2 * s * inner ℝ u c + ‖c‖ ^ 2 = r ^ 2 := by
    rw [norm_sub_sq_real] at hsend
    simp only [norm_smul, norm_neg, hu, mul_one, Real.norm_eq_abs, abs_of_pos hs,
      real_inner_smul_left, inner_neg_left] at hsend
    linarith only [hsend]
  have hfactor : (t + s) * (t - s - 2 * inner ℝ u c) = 0 := by linarith [dt, ds]
  have hinner : 2 * inner ℝ u c = t - s := by
    have := (mul_eq_zero.mp hfactor).resolve_left (add_pos ht hs).ne'
    linarith
  have hh : 2 * t * inner ℝ u c = t * (t - s) := by
    rw [mul_comm (2 : ℝ) t, mul_assoc, hinner]
  rw [hh] at dt
  linarith

private lemma body_not_ball (c : E3) (r : ℝ) : radialBody coordinate ≠ closedBall c r := by
  intro hball
  let u := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let v := EuclideanSpace.basisFun (Fin 3) ℝ 1
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1
  have hcu : coordinate u = 1 := by
    change u 0 = 1
    simp [u, EuclideanSpace.basisFun_apply]
  have hcv : coordinate v = 0 := by
    change v 0 = 0
    simp [v, EuclideanSpace.basisFun_apply]
  have hvprod := chord_product hball hv (t := 1) (s := 1) (by norm_num) (by norm_num)
    (by norm_num [hcv]) (by norm_num [hcv])
  have huprod := chord_product hball hu (t := √(5 / 4)) (s := √(3 / 4))
    (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num), hcu]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num), hcu]; norm_num)
  have hprod : √(5 / 4 : ℝ) * √(3 / 4 : ℝ) = 1 := by linarith
  have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hprod
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Polar integration in the plane reduces the area to the mean squared radius. -/
private lemma polar_area (f : E2 →L[ℝ] ℝ) (hf : ∀ x, |f x| ≤ ‖x‖) :
    volume (radialBody f) =
      ∫⁻ u : sphere (0 : E2) 1, ENNReal.ofReal ((1 + f u / 4) / 2)
        ∂(volume : Measure E2).toSphere := by
  let e := homeomorphUnitSphereProd E2
  let T : Set (sphere (0 : E2) 1 × Ioi (0 : ℝ)) :=
    (Subtype.val ∘ e.symm) ⁻¹' radialBody f
  have hT : MeasurableSet T :=
    (radialBody_closed f).measurableSet.preimage
      (measurable_subtype_coe.comp e.symm.measurable)
  have he := (volume : Measure E2).measurePreserving_homeomorphUnitSphereProd
  have hpre : e ⁻¹' T = Subtype.val ⁻¹' radialBody f := by
    ext x
    change (↑(e.symm (e x)) : E2) ∈ radialBody f ↔ (x : E2) ∈ radialBody f
    rw [e.symm_apply_apply]
  have hvol : volume (radialBody f) =
      ((volume : Measure E2).toSphere.prod (Measure.volumeIoiPow 1)) T := by
    have hrank : Module.finrank ℝ E2 - 1 = 1 := by simp
    rw [hrank] at he
    rw [← he.measure_preimage hT.nullMeasurableSet, hpre,
      comap_subtype_coe_apply (measurableSet_singleton (0 : E2)).compl,
      image_preimage_eq_inter_range, Subtype.range_coe]
    exact (measure_sdiff_null (measure_singleton (0 : E2))).symm
  rw [hvol, Measure.prod_apply hT]
  apply lintegral_congr
  intro u
  have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hρ : 0 < 1 + f u / 4 := by
    have := (abs_le.mp (hf u)).1
    linarith
  let ρ : Ioi (0 : ℝ) := ⟨√(1 + f u / 4), Real.sqrt_pos.2 hρ⟩
  have hslice : Prod.mk u ⁻¹' T = Iic ρ := by
    ext t
    change ((↑(e.symm (u, t)) : E2) ∈ radialBody f) ↔ (t : ℝ) ≤ √(1 + f u / 4)
    change ((↑((homeomorphUnitSphereProd E2).symm (u, t)) : E2) ∈ radialBody f) ↔ _
    rw [homeomorphUnitSphereProd_symm_apply_coe,
      smul_mem_radialBody f hu (show (0 : ℝ) < t.val from t.property),
      Real.le_sqrt t.property.out.le hρ.le]
  have hnull : (Measure.volumeIoiPow 1) {ρ} = 0 := by
    apply withDensity_absolutelyContinuous
    rw [comap_subtype_coe_apply measurableSet_Ioi, image_singleton, measure_singleton]
  rw [hslice, ← measure_congr (Iio_ae_eq_Iic' hnull), Measure.volumeIoiPow_apply_Iio]
  norm_num [ρ, Real.sq_sqrt hρ.le]

private lemma equal_plane_area (f : E2 →L[ℝ] ℝ) (hf : ∀ x, |f x| ≤ ‖x‖) :
    volume (radialBody f) = (volume : Measure E2).toSphere univ / 2 := by
  have hneg : volume (radialBody (-f)) = volume (radialBody f) := by
    have hpre : (fun x : E2 ↦ -x) ⁻¹' radialBody f = radialBody (-f) := by
      ext x
      simp [radialBody]
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure E2)).measure_preimage
      (radialBody_closed f).measurableSet.nullMeasurableSet
  have hsum : (2 : ℝ≥0∞) * volume (radialBody f) = (volume : Measure E2).toSphere univ := by
    have hsplit : (2 : ℝ≥0∞) * volume (radialBody f) =
        volume (radialBody f) + volume (radialBody (-f)) := by rw [hneg, two_mul]
    rw [hsplit, polar_area f hf, polar_area (-f) (by simpa using hf)]
    rw [← lintegral_add_left (by fun_prop)]
    calc
      _ = ∫⁻ _ : sphere (0 : E2) 1, (1 : ℝ≥0∞) ∂(volume : Measure E2).toSphere := by
        apply lintegral_congr
        intro u
        have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
        have hbound := abs_le.mp (hf u)
        have h₁ : 0 ≤ (1 + f u / 4) / 2 := by linarith [hbound.1]
        have h₂ : 0 ≤ (1 + (-f) u / 4) / 2 := by
          simp only [neg_apply]
          linarith [hbound.2]
        rw [← ENNReal.ofReal_add h₁ h₂]
        have htotal : (1 + f u / 4) / 2 + (1 + (-f) u / 4) / 2 = 1 := by
          simp only [neg_apply]
          ring
        rw [htotal, ENNReal.ofReal_one]
      _ = _ := by simp
  rw [← hsum, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]

private lemma body_section_area (P : AffineSubspace ℝ E3) (hP : (0 : E3) ∈ P)
    (hdim : Module.finrank ℝ P.direction = 2) :
    μHE[2] (radialBody coordinate ∩ (P : Set E3)) =
      (volume : Measure E2).toSphere univ / 2 := by
  let b := (stdOrthonormalBasis ℝ P.direction).reindex (finCongr hdim)
  let i : E2 →ₗᵢ[ℝ] E3 := P.direction.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let f : E2 →L[ℝ] ℝ := coordinate.comp i.toContinuousLinearMap
  have hdir (x : E3) : x ∈ P ↔ x ∈ P.direction := by
    simpa [vadd_eq_add] using P.vadd_mem_iff_mem_direction x hP
  have hrange : range i = (P : Set E3) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hdir _).2 (b.repr.symm z).property
    · intro hx
      exact ⟨b.repr ⟨x, (hdir x).1 hx⟩, by simp [i]⟩
  have hpre : i ⁻¹' radialBody coordinate = radialBody f := by
    ext x
    change ‖i x‖ ^ 3 - ‖i x‖ ≤ coordinate (i x) / 4 ↔
      ‖x‖ ^ 3 - ‖x‖ ≤ coordinate (i x) / 4
    rw [i.norm_map]
  rw [← hrange, ← image_preimage_eq_inter_range, i.isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hpre]
  exact equal_plane_area f (fun x ↦ by
    change |coordinate (i x)| ≤ ‖x‖
    rw [← i.norm_map x]
    exact coordinate_bound (i x))

theorem OMA.solution : type_of% @OMA.S_mo_151087.main := by
  have hsmall : ball (0 : E3) (2 / 3) ⊆ radialBody coordinate := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    exact small_mem x hx.le
  refine ⟨radialBody coordinate, body_compact, body_convex, ⟨0, ?_⟩, ⟨0, ?_⟩,
    body_not_ball⟩
  · exact interior_maximal hsmall isOpen_ball (mem_ball_self (by norm_num))
  · exact ⟨small_mem 0 (by norm_num), (volume : Measure E2).toSphere univ / 2, body_section_area⟩
