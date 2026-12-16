import OMAStatements.S_mo_227870

namespace FluxProof
open OMA.S_mo_227870 MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal unitInterval
noncomputable section

private theorem test_exists :
    ∃ (K : Set (Space 1)) (ψ : Space 1 → ℝ) (x v : Space 1),
      IsCompact K ∧ UnitTest K ψ ∧ fderiv ℝ ψ x v ≠ 0 := by
  let b : ContDiffBump (0 : Space 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let K := tsupport (b : Space 1 → ℝ)
  let E := ∫ x in K, (b x)^2 + ‖fderiv ℝ (b : Space 1 → ℝ) x‖^2
  let c := (|E| + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let ψ : Space 1 → ℝ := fun x => c * b x
  have hb : ContDiff ℝ ∞ (b : Space 1 → ℝ) := b.contDiff
  have hd : ContDiff ℝ ∞ ψ := contDiff_const.mul hb
  have hne : ∃ x v, fderiv ℝ ψ x v ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy⟩ := exists_norm_eq (Space 1) (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have h1 : b y = 0 := b.zero_of_le_dist (by rw [dist_zero_right, hy])
    have he := is_const_of_fderiv_eq_zero (hd.differentiable (by simp))
      (fun x => ContinuousLinearMap.ext (h x)) 0 y
    simp [ψ, h0, h1, hc.ne'] at he
  obtain ⟨x, v, hv⟩ := hne
  refine ⟨K, ψ, x, v, b.hasCompactSupport, ⟨hd, tsupport_mul_subset_right (f := fun _ => c) (g := (b : Space 1 → ℝ)), ?_⟩, hv⟩
  calc
    _ = ∫ y in K, c^2 * ((b y)^2 + ‖fderiv ℝ (b : Space 1 → ℝ) y‖^2) := by
      apply setIntegral_congr_fun (show IsCompact K from b.hasCompactSupport).measurableSet
      intro y _
      dsimp [ψ]
      rw [fderiv_const_mul (hb.differentiable (by simp) y), norm_smul,
        Real.norm_eq_abs, abs_of_pos hc]
      ring
    _ = c^2 * E := integral_const_mul _ _
    _ ≤ 1 := by
      unfold c
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
      nlinarith [le_abs_self E, abs_nonneg E]

private theorem raw : RawCounterexample := by
  obtain ⟨K, ψ, y, v, hK, hψ, hy⟩ := test_exists
  let d : Space 1 → ℝ := fun x => fderiv ℝ ψ x v
  have hd : Continuous d := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : tsupport d ⊆ K := (tsupport_fderiv_apply_subset ℝ v).trans hψ.2.1
  have hc : HasCompactSupport d := hK.of_isClosed_subset (isClosed_tsupport _) hs
  let φ : Space 1 → ℝ → Space 1 := fun x l => (-l * d x) • v
  let ν : Family 1 := fun _ => ⟨Measure.dirac 1, inferInstance⟩
  refine ⟨univ, φ, ν, isOpen_univ, ?_, ?_, ⟨1, one_pos, ?_⟩, ?_,
    0, K, ψ, subset_univ _, hK, hψ, ?_⟩
  · refine ⟨fun l => Continuous.aemeasurable (by unfold φ; fun_prop),
      Eventually.of_forall (fun x => by unfold φ; fun_prop), ?_⟩
    intro M _
    refine ⟨fun x => M * ‖d x‖ * ‖v‖, ?_, Eventually.of_forall ?_⟩
    · intro L _ _
      exact ((continuous_const.mul hd.norm).mul continuous_const).memLp_of_hasCompactSupport
        (hc.norm.mul_left.mul_right)
    · intro x l hl
      unfold φ
      rw [norm_smul, norm_mul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_le.mpr hl) (norm_nonneg _)) (norm_nonneg _)
  · intro f
    simp [ν, aemeasurable_const]
  · simp [Supported, ν]
  · intro p L _ _ ε hε
    exact ⟨{0}, fun i => ⟨0, by simp, fun f _ => by simpa using hε.le⟩⟩
  · have hi : 0 < ∫ x, d x * d x :=
      (hd.mul hd).integral_pos_of_hasCompactSupport_nonneg_nonzero
        hc.mul_right (fun x => mul_self_nonneg _) (mul_ne_zero hy hy)
    suffices pairing K φ 0 ν ψ = ∫ x, d x * d x by rw [this]; exact hi.ne'
    rw [pairing, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x => d x * d x) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_mul])]
    apply setIntegral_congr_fun hK.measurableSet
    intro x _
    simp [ν, φ, d]

variable {n : ℕ} {K Ω : Set (Space n)} {μ : ℕ → Family n} {ρ : Family n}

private theorem localWeak (hw : WeakConverges Ω μ ρ) (hK : K ⊆ Ω)
    (hm : MeasurableSet K) : WeakConverges K μ ρ := by
  intro f g hg
  have hi : Integrable (K.indicator g) (volume.restrict Ω) := by
    rw [integrable_indicator_iff hm, IntegrableOn, Measure.restrict_restrict_of_subset hK]
    exact hg
  have eq (a : Space n → ℝ) : (fun x => a x * K.indicator g x) = K.indicator (fun x => a x * g x) :=
    funext fun _ => (indicator_mul_right K a g).symm
  simpa only [eq, integral_indicator hm,
    Measure.restrict_restrict_of_subset hK] using hw f _ hi

private theorem probBound (m : ProbabilityMeasure ℝ) {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ l, ‖f l‖ ≤ a) : ‖∫ l, f l ∂(m : Measure ℝ)‖ ≤ a := by
  simpa using norm_integral_le_of_norm_le_const (μ := (m : Measure ℝ))
    (Eventually.of_forall h)

private theorem limitSupport [IsFiniteMeasure (volume.restrict K)]
    (hw : WeakConverges K μ ρ) (hm : WeakMeasurable K ρ)
    {M : ℝ} (hb : ∀ k, Supported K M (μ k)) : Supported K M ρ := by
  let f : C(ℝ, ℝ) := ⟨fun l => min 1 (max 0 (|l| - M)), by fun_prop⟩
  have hf (l : ℝ) : 0 ≤ f l := le_min zero_le_one (le_max_left _ _)
  have he (l : ℝ) : f l = 0 ↔ l ∈ Icc (-M) M := by
    change min 1 (max 0 (|l| - M)) = 0 ↔ -M ≤ l ∧ l ≤ M
    rw [← abs_le]
    constructor
    · intro h
      by_contra! h'
      exact (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h'))).ne' h
    · intro h
      rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]
  have hle (l : ℝ) : ‖f l‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf l)]
    exact min_le_left _ _
  let moment : Family n → Space n → ℝ := fun ν x => ∫ l, f l ∂(ν x : Measure ℝ)
  have hlim : Tendsto (fun r => ∫ x in K, moment (μ r) x) atTop (𝓝 (∫ x in K, moment ρ x)) := by
    simpa only [mul_one] using hw f (fun _ => 1) (integrable_const _)
  have hz (r : ℕ) : ∫ x in K, moment (μ r) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hb r] with x hx
    apply integral_eq_zero_of_ae
    have hu : ∀ᵐ l ∂(μ r x : Measure ℝ), l ∈ Icc (-M) M := ae_iff.mpr hx
    exact hu.mono fun l hl => (he l).mpr hl
  simp only [hz] at hlim
  have hzero : (∫ x in K, moment ρ x) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi : Integrable (moment ρ) (volume.restrict K) :=
    .of_bound (hm f).aestronglyMeasurable 1 (.of_forall fun x => probBound (ρ x) hle)
  have ha := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ moment ρ from fun x => integral_nonneg hf) hi).mp hzero
  filter_upwards [ha] with x hx
  have hj : Integrable f (ρ x : Measure ℝ) :=
    .of_bound f.continuous.aestronglyMeasurable 1 (.of_forall hle)
  have ht := (integral_eq_zero_iff_of_nonneg hf hj).mp hx
  exact ae_iff.mp (show ∀ᵐ l ∂(ρ x : Measure ℝ), l ∈ Icc (-M) M from
    ht.mono fun l hl => (he l).mp hl)

private abbrev Curves := C(I, ℝ)

private theorem polyBound (m : ℕ) (f : Curves) :
    ‖bernsteinApproximation m f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [bernsteinApproximation.apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin (m+1), bernstein m k t * ‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bernstein_nonneg]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) bernstein_nonneg
    _ = _ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]

private def poly (A : Space n → Curves) (m : ℕ) (x : Space n) :=
  bernsteinApproximation m (A x)

private theorem polyInt {A : Space n → Curves}
    (hi : ∀ t, Integrable (fun x => A x t) (volume.restrict K)) (m : ℕ) :
    Integrable (poly A m) (volume.restrict K) := by
  have he : poly A m = fun x => ∑ k : Fin (m+1),
      A x (bernstein.z k) • bernstein m k := by
    funext x
    ext t
    simp [poly, bernsteinApproximation.apply, ContinuousMap.sum_apply, mul_comm]
  rw [he]
  refine integrable_finsetSum Finset.univ (f := fun (i : Fin (m+1)) x =>
    A x (bernstein.z i) • bernstein m i) ?_
  intro i _
  exact (hi (bernstein.z i)).smul_const (bernstein m i)

private def avg (q : C(ℝ, I)) (ν : Family n) (A : Space n → Curves) (x : Space n) :=
  ∫ l, A x (q l) ∂(ν x : Measure ℝ)

private theorem curveInt (q : C(ℝ, I)) (m : ProbabilityMeasure ℝ) (f : Curves) :
    Integrable (fun l => f (q l)) (m : Measure ℝ) :=
  .of_bound (f.continuous.comp q.continuous).aestronglyMeasurable ‖f‖
    (.of_forall fun _ => f.norm_coe_le_norm _)

private theorem avgDiff (q : C(ℝ, I)) (ν : Family n) (A B : Space n → Curves) (x : Space n) :
    ‖avg q ν A x - avg q ν B x‖ ≤ ‖A x - B x‖ := by
  unfold avg
  rw [← integral_sub (curveInt q _ _) (curveInt q _ _)]
  exact probBound (ν x) fun l => (A x - B x).norm_coe_le_norm (q l)

private def term (q : C(ℝ, I)) (ν : Family n) (A : Space n → Curves)
    (m : ℕ) (k : Fin (m+1)) (x : Space n) :=
  (∫ l, bernstein m k (q l) ∂(ν x : Measure ℝ)) * A x (bernstein.z k)

private theorem avgPoly (q : C(ℝ, I)) (ν : Family n) (A : Space n → Curves) (m : ℕ) :
    avg q ν (poly A m) = fun x => ∑ k, term q ν A m k x := by
  funext x
  simp only [avg, poly, bernsteinApproximation.apply, smul_eq_mul, term]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  · exact fun k _ => (curveInt q (ν x) (bernstein m k)).mul_const _

private theorem termInt (q : C(ℝ, I)) {ν : Family n} (hν : WeakMeasurable K ν)
    {A : Space n → Curves} (hi : ∀ t, Integrable (fun x => A x t) (volume.restrict K))
    (m : ℕ) (k : Fin (m+1)) : Integrable (term q ν A m k) (volume.restrict K) :=
  (hi _).bdd_mul (hν ((bernstein m k).comp q)).aestronglyMeasurable
    (.of_forall fun x => probBound (ν x) fun l => (bernstein m k).norm_coe_le_norm (q l))

private theorem avgInt (q : C(ℝ, I)) {ν : Family n} (hν : WeakMeasurable K ν)
    {A : Space n → Curves} (hi : ∀ t, Integrable (fun x => A x t) (volume.restrict K))
    (ha : Integrable A (volume.restrict K)) :
    Integrable (avg q ν A) (volume.restrict K) := by
  refine ha.mono (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m => avg q ν (poly A m)) ?_ ?_) ?_
  · intro m
    rw [avgPoly]
    exact (integrable_finsetSum _ fun k _ => termInt q hν hi m k).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun m => avgDiff q ν (poly A m) A x)
      (tendsto_iff_norm_sub_tendsto_zero.mp (bernsteinApproximation_uniform (A x)))
  · exact .of_forall fun x => probBound (ν x) fun l => (A x).norm_coe_le_norm (q l)

private theorem polyLimit (q : C(ℝ, I)) (hw : WeakConverges K μ ρ)
    (hm : ∀ r, WeakMeasurable K (μ r)) (hρ : WeakMeasurable K ρ)
    {A : Space n → Curves} (hi : ∀ t, Integrable (fun x => A x t) (volume.restrict K))
    (m : ℕ) :
    Tendsto (fun r => ∫ x in K, avg q (μ r) (poly A m) x) atTop
      (𝓝 (∫ x in K, avg q ρ (poly A m) x)) := by
  have he (ν : Family n) (hν : WeakMeasurable K ν) :
      (∫ x in K, avg q ν (poly A m) x) = ∑ k, ∫ x in K, term q ν A m k x := by
    rw [avgPoly, integral_finsetSum _ (fun k _ => termInt q hν hi m k)]
  simp only [he ρ hρ, fun r => he (μ r) (hm r)]
  exact tendsto_finsetSum _ fun k _ =>
    hw ((bernstein m k).comp q) _ (hi (bernstein.z k))

private theorem avgLimit (q : C(ℝ, I)) (hw : WeakConverges K μ ρ)
    (hm : ∀ r, WeakMeasurable K (μ r)) (hρ : WeakMeasurable K ρ)
    {A : Space n → Curves} (hi : ∀ t, Integrable (fun x => A x t) (volume.restrict K))
    {b : Space n → ℝ} (hb : Integrable b (volume.restrict K))
    (hle : ∀ᵐ x ∂(volume.restrict K), ‖A x‖ ≤ b x) :
    Tendsto (fun r => ∫ x in K, avg q (μ r) A x) atTop (𝓝 (∫ x in K, avg q ρ A x)) := by
  have ha : Integrable A (volume.restrict K) := by
    refine hb.mono' ?_ hle
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (polyInt hi m).aestronglyMeasurable)
      (.of_forall fun x => bernsteinApproximation_uniform (A x))
  let err (m : ℕ) (x : Space n) := ‖poly A m x - A x‖
  have herr (m : ℕ) : Integrable (err m) (volume.restrict K) :=
    ((polyInt hi m).sub ha).norm
  have he : Tendsto (fun m => ∫ x in K, err m x) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict K) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖A x‖ + ‖A x‖)
      (fun m => (herr m).aestronglyMeasurable) (ha.norm.add ha.norm) ?_ ?_
    · intro m
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ err m x from norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_left (polyBound m (A x)) _)
    · exact .of_forall fun x =>
        tendsto_iff_norm_sub_tendsto_zero.mp (bernsteinApproximation_uniform (A x))
  have hd (m : ℕ) (ν : Family n) (hν : WeakMeasurable K ν) :
      dist (∫ x in K, avg q ν (poly A m) x) (∫ x in K, avg q ν A x) ≤
        ∫ x in K, err m x := by
    have hp : Integrable (avg q ν (poly A m)) (volume.restrict K) := by
      rw [avgPoly]
      exact integrable_finsetSum _ fun k _ => termInt q hν hi m k
    have hv := avgInt q hν hi ha
    rw [dist_eq_norm, ← integral_sub hp hv]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hp.sub hv).norm (herr m) fun x => avgDiff q ν (poly A m) A x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm'⟩ := (he.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (polyLimit q hw hm hρ hi m)
    (ε / 3) (by positivity)] with r hr
  have h1 := hd m (μ r) (hm r)
  rw [dist_comm] at h1
  refine (dist_triangle4 _ (∫ x in K, avg q (μ r) (poly A m) x)
    (∫ x in K, avg q ρ (poly A m) x) _).trans_lt ?_
  linarith [hd m ρ hρ]

private theorem curveLimit [IsFiniteMeasure (volume.restrict K)]
    (hw : WeakConverges K μ ρ) (hm : ∀ r, WeakMeasurable K (μ r))
    (hρ : WeakMeasurable K ρ) {M : ℝ} (hM : 0 < M) (hs : ∀ r, Supported K M (μ r))
    (H : Space n → ℝ → ℝ)
    (hc : ∀ᵐ x ∂(volume.restrict K), Continuous (H x))
    (hmeas : ∀ l, AEMeasurable (fun x => H x l) (volume.restrict K))
    {b : Space n → ℝ} (hb : Integrable b (volume.restrict K))
    (hle : ∀ᵐ x ∂(volume.restrict K), ∀ l ∈ Icc (-M) M, ‖H x l‖ ≤ b x) :
    Tendsto (fun r => ∫ x in K, ∫ l, H x l ∂(μ r x : Measure ℝ)) atTop
      (𝓝 (∫ x in K, ∫ l, H x l ∂(ρ x : Measure ℝ))) := by
  classical
  have h : -M < M := by linarith
  let e := iccHomeoI (-M) M h
  let q : C(ℝ, I) := ⟨fun l => e (projIcc (-M) M h.le l),
    e.continuous.comp continuous_projIcc⟩
  let A : Space n → Curves := fun x =>
    if h' : Continuous (H x) then
      ⟨fun t => H x (e.symm t), h'.comp (continuous_subtype_val.comp e.symm.continuous)⟩
    else 0
  have he (x) (hx : Continuous (H x)) (t : I) : A x t = H x (e.symm t) := by
    simp [A, hx]
  have hi (t : I) : Integrable (fun x => A x t) (volume.restrict K) := by
    refine (hb.mono' (hmeas (e.symm t)).aestronglyMeasurable
      (hle.mono fun x hx => hx _ (e.symm t).property)).congr ?_
    exact hc.mono fun x hx => (he x hx t).symm
  have ha : ∀ᵐ x ∂(volume.restrict K), ‖A x‖ ≤ b x := by
    filter_upwards [hc, hle] with x hx hl
    have hn := (norm_nonneg _).trans (hl M ⟨h.le, le_rfl⟩)
    exact (ContinuousMap.norm_le _ hn).mpr fun t => by
      rw [he x hx]
      exact hl _ (e.symm t).property
  have eq (ν : Family n) (hν : Supported K M ν) :
      (∫ x in K, ∫ l, H x l ∂(ν x : Measure ℝ)) = ∫ x in K, avg q ν A x := by
    apply integral_congr_ae
    filter_upwards [hc, hν] with x hx hu
    apply integral_congr_ae
    have ht : ∀ᵐ l ∂(ν x : Measure ℝ), l ∈ Icc (-M) M := ae_iff.mpr hu
    filter_upwards [ht] with l hl
    rw [he x hx]
    simp [q, projIcc_of_mem _ hl]
  simp only [fun r => eq (μ r) (hs r), eq ρ (limitSupport hw hρ hs)]
  exact avgLimit q hw hm hρ hi hb ha

private theorem pairLimit {φ : Space n → ℝ → Space n} (hφ : FluxCondition Ω φ)
    (hw : WeakConverges Ω μ ρ) (hm : ∀ r, WeakMeasurable Ω (μ r))
    (hρ : WeakMeasurable Ω ρ) {M : ℝ} (hM : 0 < M) (hs : ∀ r, Supported Ω M (μ r))
    (p : ℝ) (hk : K ⊆ Ω) (hK : IsCompact K) {ψ : Space n → ℝ} (hψ : UnitTest K ψ) :
    Tendsto (fun r => pairing K φ p (μ r) ψ) atTop (𝓝 (pairing K φ p ρ ψ)) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hsub : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hk le_rfl
  have hμ (r) : WeakMeasurable K (μ r) := fun f => (hm r f).mono_measure hsub
  have hν : WeakMeasurable K ρ := fun f => (hρ f).mono_measure hsub
  have hs' (r) : Supported K M (μ r) := (hs r).filter_mono (ae_mono hsub)
  let R := M + |p|
  obtain ⟨a, ha, hbound⟩ := hφ.2.2 R (by unfold R; positivity)
  have hi : Integrable a (volume.restrict K) := (ha K hk hK).integrable (by norm_num)
  have hd := hψ.1.continuous_fderiv (by simp)
  have hb : Integrable (fun x => ‖fderiv ℝ ψ x‖ * (a x + a x)) (volume.restrict K) :=
    IntegrableOn.continuousOn_mul hd.norm.continuousOn (hi.add hi) hK
  refine curveLimit (localWeak hw hk hK.measurableSet) hμ hν hM hs'
    (fun x l => -(fderiv ℝ ψ x (φ x (max p l) - φ x p))) ?_ ?_ hb ?_
  · filter_upwards [hφ.2.1.filter_mono (ae_mono hsub)] with x hx
    exact ((fderiv ℝ ψ x).continuous.comp
      ((hx.comp (continuous_const.max continuous_id)).sub continuous_const)).neg
  · intro l
    have hc : Continuous (fun z : (Space n →L[ℝ] ℝ) × Space n => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.measurable.comp_aemeasurable (hd.aemeasurable.prodMk
      (((hφ.1 (max p l)).sub (hφ.1 p)).mono_measure hsub))).neg
  · filter_upwards [hbound.filter_mono (ae_mono hsub)] with x hx
    intro l hl
    have hp : p ∈ Icc (-R) R := abs_le.mp (by unfold R; linarith)
    have hl' : max p l ∈ Icc (-R) R :=
      ⟨hp.1.trans (le_max_left _ _), max_le hp.2 (hl.2.trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
    rw [norm_neg]
    exact ((fderiv ℝ ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hx _ hl') (hx _ hp))) (norm_nonneg _))

private theorem centered : CenteredConvergence := by
  intro n Ω _ φ hφ ν ρ hm hρ hb hcomp s _ hw p K hk hK ε hε
  obtain ⟨M, hM, hs⟩ := hb
  obtain ⟨J, hJ⟩ := hcomp p K hk hK (ε / 2) (half_pos hε)
  let close (j r : ℕ) := ∀ ψ, UnitTest K ψ →
    |pairing K φ p (ν (s r)) ψ - pairing K φ p (ν j) ψ| ≤ ε / 2
  have hf : ∀ᶠ r in atTop, ∀ j ∈ J, close j r → ∃ᶠ k in atTop, close j k := by
    refine (eventually_all_finset J).mpr fun j _ => ?_
    by_cases h : ∃ᶠ k in atTop, close j k
    · exact .of_forall fun _ _ => h
    · exact (not_frequently.mp h).mono fun _ hn hc => (hn hc).elim
  filter_upwards [hf] with r hr
  obtain ⟨j, hj, hjr⟩ := hJ (s r)
  intro ψ hψ
  have ht := pairLimit hφ hw (fun i => hm (s i)) hρ hM (fun i => hs (s i)) p hk hK hψ
  have hlim : |pairing K φ p ρ ψ - pairing K φ p (ν j) ψ| ≤ ε / 2 :=
    le_of_tendsto_of_frequently (ht.sub_const _).abs
      ((hr j hj hjr).mono fun k h => h ψ hψ)
  rw [abs_sub_comm] at hlim
  exact (abs_sub_le _ (pairing K φ p (ν j) ψ) _).trans
    ((add_le_add (hjr ψ hψ) hlim).trans (by linarith))

end
end FluxProof

theorem OMA.solution : type_of% @OMA.S_mo_227870.main :=
  ⟨FluxProof.raw, FluxProof.centered⟩
