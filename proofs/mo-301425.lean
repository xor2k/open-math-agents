import OMAStatements.S_mo_301425

namespace OMA.Mo301425

open OMA.S_mo_301425 Set Metric Filter
open scoped ENNReal NNReal Topology

private lemma mul_variation_le_of_dist {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {p : ℝ → E} {q : ℝ → F} {s : Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, ∀ y ∈ s, c * dist (p x) (p y) ≤ dist (q x) (q y)) :
    ENNReal.ofReal c * eVariationOn p s ≤ eVariationOn q s := by
  have h' (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) :
      ENNReal.ofReal c * edist (p x) (p y) ≤ edist (q x) (q y) := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  rw [eVariationOn, ENNReal.mul_iSup]
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => h' _ (hus _) _ (hus _)).trans (eVariationOn.sum_le hu hus)

variable {n : ℕ} {M : Set (Eucl 2)} {f : Eucl 2 → Eucl n}
  {J : Eucl 2 → Eucl 2 →L[ℝ] Eucl n}

private lemma local_dist_lower (hM : Convex ℝ M)
    (hf : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x) (hJ : ContinuousOn J M)
    {a c : ℝ} (hc : c < a) (ha : ∀ x ∈ M, ∀ v, a * ‖v‖ ≤ ‖J x v‖)
    (x : Eucl 2) (hx : x ∈ M) :
    ∃ r > 0, ∀ y ∈ M ∩ ball x r, ∀ z ∈ M ∩ ball x r, c * dist y z ≤ dist (f y) (f z) := by
  obtain ⟨r, hr, hJr⟩ := Metric.continuousWithinAt_iff.mp (hJ x hx) (a - c) (sub_pos.mpr hc)
  refine ⟨r, hr, fun y hy z hz => ?_⟩
  -- The convex-ball mean value estimate with a fixed linear part is used in arxiv-2211.14630.
  have herr := (hM.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := J x) (fun w hw => (hf w hw.1).mono inter_subset_left)
    (fun w hw => le_of_lt (by simpa only [dist_eq_norm] using hJr hw.1 hw.2)) hz hy
  have htriangle := norm_le_norm_sub_add (J x (y - z)) (f y - f z)
  rw [norm_sub_rev] at htriangle
  rw [dist_eq_norm, dist_eq_norm]
  linarith [ha x hx (y - z)]

/-- Local distance bounds along a continuous curve extend to its variation by subdivision. -/
private lemma lower_variation (p : ℝ → Eucl 2) (hp : ContinuousOn p timeInterval)
    (hpM : MapsTo p timeInterval M) {c : ℝ} (hc : 0 ≤ c)
    (hlocal : ∀ x ∈ M, ∃ r > 0,
      ∀ y ∈ M ∩ ball x r, ∀ z ∈ M ∩ ball x r, c * dist y z ≤ dist (f y) (f z)) :
    ENNReal.ofReal c * eVariationOn p timeInterval ≤ eVariationOn (f ∘ p) timeInterval := by
  let γ : unitInterval → Eucl 2 := fun t => p t
  have hγ : Continuous γ := continuousOn_iff_continuous_domRestrict.mp hp
  choose r hr hloc using fun t : unitInterval => hlocal (p t) (hpM t.2)
  let U (t : unitInterval) := γ ⁻¹' ball (γ t) (r t)
  obtain ⟨t, ht0, ht, ⟨N, hN⟩, hcover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (fun _ => isOpen_ball.preimage hγ)
    (fun s _ => mem_iUnion.mpr ⟨s, mem_ball_self (hr s)⟩)
  let u : ℕ → ℝ := fun i => t i
  have hu : Monotone u := fun _ _ h => ht h
  have hu0 : u 0 = 0 := by simp [u, ht0]
  have huN : u N = 1 := by simp [u, hN N le_rfl]
  rw [show timeInterval = Icc (u 0) (u N) by rw [hu0, huN],
    ← eVariationOn.sum' p hu (n := N), ← eVariationOn.sum' (f ∘ p) hu (n := N), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨j, hj⟩ := hcover i
  apply mul_variation_le_of_dist hc
  have hpoint (s : ℝ) (hs : s ∈ Icc (u i) (u (i + 1))) : p s ∈ M ∩ ball (p j) (r j) := by
    have hsI : s ∈ timeInterval := ⟨(t i).2.1.trans hs.1, hs.2.trans (t (i + 1)).2.2⟩
    have hsub : (⟨s, hsI⟩ : unitInterval) ∈ Icc (t i) (t (i + 1)) := hs
    have hball : (⟨s, hsI⟩ : unitInterval) ∈ U j := hj hsub
    change p s ∈ ball (p j) (r j) at hball
    exact ⟨hpM hsI, hball⟩
  exact fun x hx y hy => hloc j (p x) (hpoint x hx) (p y) (hpoint y hy)

private lemma controls_lengths (hM : Convex ℝ M)
    (hf : ∀ x ∈ M, HasFDerivWithinAt f (J x) M x) (hJ : ContinuousOn J M)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hstretch : ∀ x ∈ M, ∀ v, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖) :
    ControlsLengths M f a b := by
  have hLip : LipschitzOnWith ⟨b, hb.le⟩ f M :=
    hM.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hf fun x hx =>
      (J x).opNorm_le_bound hb.le fun v => (hstretch x hx v).2
  have hcurve (p : ℝ → Eucl 2) (hp : CurveIn M p) :
      BoundedVariationOn (f ∘ p) timeInterval ∧
      a * arcLength p ≤ arcLength (f ∘ p) ∧ arcLength (f ∘ p) ≤ b * arcLength p := by
    obtain ⟨hp, hpM, hpBV⟩ := hp
    have hfp := hLip.comp_boundedVariationOn hpM hpBV
    refine ⟨hfp, ?_, ?_⟩
    · have hlim : Tendsto (fun c : ℝ => c * arcLength p) (𝓝[<] a) (𝓝 (a * arcLength p)) :=
        (continuous_id.mul_const _).continuousAt.continuousWithinAt
      apply le_of_tendsto hlim
      refine eventually_nhdsWithin_of_forall fun c hc => ?_
      by_cases hc0 : 0 ≤ c
      · have h := lower_variation p hp hpM hc0
          (local_dist_lower hM hf hJ hc fun x hx v => (hstretch x hx v).1)
        simpa only [arcLength, ENNReal.toReal_ofReal_mul _ _ hc0] using ENNReal.toReal_mono hfp h
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc0)
          ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg
    · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hpBV)
        (hLip.comp_eVariationOn_le hpM)
      rw [ENNReal.toReal_mul] at h
      exact h
  refine ⟨hcurve, ?_⟩
  intro p q hp hq hqpos
  obtain ⟨_, hpl, hpu⟩ := hcurve p hp
  obtain ⟨_, hql, hqu⟩ := hcurve q hq
  have hqf := (mul_pos ha hqpos).trans_le hql
  refine ⟨hqf, ?_, ?_⟩
  · rw [div_mul_div_comm]
    exact div_le_div₀ ENNReal.toReal_nonneg hpl hqf hqu
  · rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg hb.le ENNReal.toReal_nonneg) hpu (mul_pos ha hqpos) hql

/-- Take a positive minimum of the stretches on the compact set of unit directions. -/
private lemma compact_stretch (hK : IsCompact M) (hJ : ContinuousOn J M)
    (hinj : ∀ x ∈ M, Function.Injective (J x)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ M, ∀ v, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖ := by
  let S := M ×ˢ sphere (0 : Eucl 2) 1
  let stretch (z : Eucl 2 × Eucl 2) : ℝ := ‖J z.1 z.2‖
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn stretch S :=
    ((hJ.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
      continuous_snd.continuousOn).norm
  have hpos : ∀ z ∈ S, 0 < stretch z := by
    intro z hz
    have hunit : ‖z.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
    have hz0 : z.2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hunit
      exact zero_ne_one hunit
    exact norm_pos_iff.mpr (fun h => hz0 (hinj _ hz.1 (h.trans (map_zero _).symm)))
  obtain ⟨a, ha, hlower⟩ := hS.exists_forall_le' hcont hpos
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hJ
  refine ⟨a, max 1 B, ha, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx v
  constructor
  · by_cases hv : v = 0
    · simp [hv]
    have hu : (‖v‖⁻¹ : ℝ) • v ∈ sphere (0 : Eucl 2) 1 := by
      rw [mem_sphere, dist_zero_right]
      simpa using (norm_smul_inv_norm (𝕜 := ℝ) hv)
    have hl := hlower (x, (‖v‖⁻¹ : ℝ) • v) ⟨hx, hu⟩
    change a ≤ ‖J x ((‖v‖⁻¹ : ℝ) • v)‖ at hl
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at hl
    exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mp hl
  · exact (J x).le_of_opNorm_le ((hB x hx).trans (le_max_right _ _)) v

private lemma segment_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    eVariationOn (fun t : ℝ => t • v) timeInterval = ENNReal.ofReal ‖v‖ := by
  have hLip : LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm]
    rw [mul_comm]
  refine le_antisymm ?_ ?_
  · simpa [timeInterval, enorm_eq_nnnorm] using
      hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id timeInterval)
  · have h0 : (0 : ℝ) ∈ timeInterval := by simp [timeInterval]
    have h1 : (1 : ℝ) ∈ timeInterval := by simp [timeInterval]
    simpa only [zero_smul, one_smul, edist_dist, dist_zero_left]
      using eVariationOn.edist_le (fun t : ℝ => t • v) h0 h1

private lemma arcLength_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    arcLength (fun t : ℝ => t • v) = ‖v‖ := by
  rw [arcLength, segment_variation, ENNReal.toReal_ofReal (norm_nonneg _)]

private lemma axis_unit (i : Fin 2) :
    CurveIn univ (axisSegment i) ∧ arcLength (axisSegment i) = 1 := by
  unfold axisSegment
  refine ⟨⟨(continuous_id.smul continuous_const).continuousOn, mapsTo_univ _ _, ?_⟩, ?_⟩
  · simp [BoundedVariationOn, segment_variation]
  · simp [arcLength_segment, PiLp.norm_single]

-- The coordinate construction of linear maps on Euclidean space follows mo-353710.
private noncomputable def diagonal (d : Fin 2 → ℝ) : Eucl 2 →L[ℝ] Eucl 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => d i * v i)
      map_add' := by
        intro v w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c v
        ext i
        simp [mul_left_comm] }

private lemma diagonal_apply (d : Fin 2 → ℝ) (v : Eucl 2) (i : Fin 2) :
    diagonal d v i = d i * v i := rfl

private lemma diagonal_axis_length (d : Fin 2 → ℝ) (i : Fin 2) :
    arcLength (diagonal d ∘ axisSegment i) = |d i| := by
  have he : diagonal d ∘ axisSegment i =
      fun t => t • diagonal d (PiLp.single 2 i (1 : ℝ)) := by
    funext t
    simp [axisSegment]
  have hsingle : diagonal d (PiLp.single 2 i (1 : ℝ)) = PiLp.single 2 i (d i) := by
    ext j
    by_cases h : j = i <;> simp [diagonal_apply, h]
  rw [he, arcLength_segment, hsingle, PiLp.norm_single, Real.norm_eq_abs]

/-- Diagonal stretches in the two coordinate directions attain the bounds. -/
private lemma sharp_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : AttainsBounds a b := by
  let d (i : Fin 2) := if i = 0 then b else a
  have hd (i : Fin 2) : a ≤ d i ∧ d i ≤ b := by
    by_cases hi : i = 0 <;> simp [d, hi, hab]
  have hd0 (i : Fin 2) : 0 ≤ d i := ha.le.trans (hd i).1
  have hb : 0 < b := ha.trans_le hab
  refine ⟨diagonal d, ?_, (axis_unit 0).1, (axis_unit 1).1, (axis_unit 0).2, (axis_unit 1).2,
    ?_, ?_⟩
  · intro v
    have hsq (r : ℝ) : (r * ‖v‖) ^ 2 = ∑ i : Fin 2, r ^ 2 * (v i) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    have hTv : ‖diagonal d v‖ ^ 2 = ∑ i : Fin 2, (d i) ^ 2 * (v i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [diagonal_apply, mul_pow]
    constructor
    · apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).mp
      rw [hsq, hTv]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right ((sq_le_sq₀ ha.le (hd0 i)).mpr (hd i).1) (sq_nonneg _)
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb.le (norm_nonneg _))).mp
      rw [hTv, hsq]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hd0 i) hb.le).mpr (hd i).2) (sq_nonneg _)
  · rw [diagonal_axis_length]
    simp [d, abs_of_pos hb]
  · rw [diagonal_axis_length]
    simp [d, abs_of_pos ha]

end OMA.Mo301425

open OMA.S_mo_301425 OMA.Mo301425

theorem OMA.solution : type_of% @OMA.S_mo_301425.main := by
  constructor
  · intro n M f J hM hf hJ
    constructor
    · exact fun _ _ ha hb hstretch => controls_lengths hM hf hJ ha hb hstretch
    · intro hK hinj
      obtain ⟨a, b, ha, hb, hstretch⟩ := compact_stretch hK hJ hinj
      exact ⟨a, b, ha, hb, controls_lengths hM hf hJ ha hb hstretch⟩
  · exact fun _ _ ha hab => sharp_bounds ha hab
