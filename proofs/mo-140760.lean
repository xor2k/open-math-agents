import OMAStatements.S_mo_140760

open MeasureTheory Set Filter OMA.S_mo_140760
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace OMA_mo_140760

noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma evaluate_sub_measures (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X →ᵇ ℝ) :
    evaluate (μ.toSignedMeasure - ν.toSignedMeasure) f = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := by
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  have heq : s.toJordanDecomposition.posPart + ν = s.toJordanDecomposition.negPart + μ := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    have hj := s.toSignedMeasure_toJordanDecomposition
    change s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure = μ.toSignedMeasure - ν.toSignedMeasure at hj
    simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp hj)
  have hint := congrArg (fun m : Measure X => ∫ x, f x ∂m) heq
  rw [integral_add_measure (f.integrable s.toJordanDecomposition.posPart) (f.integrable ν),
    integral_add_measure (f.integrable s.toJordanDecomposition.negPart) (f.integrable μ)] at hint
  change (∫ x, f x ∂s.toJordanDecomposition.posPart) - _ = _
  linarith

-- Adding a point mass allows normalization by a strictly positive mass.
private lemma finiteMeasure_firstCountable [TopologicalSpace.SeparableSpace X] (x : X) :
    FirstCountableTopology (FiniteMeasure X) := by
  let : Nonempty X := ⟨x⟩
  let δ : FiniteMeasure X := ⟨Measure.dirac x, inferInstance⟩
  have hδ (μ : FiniteMeasure X) : μ + δ ≠ 0 := by
    intro h
    have he := congrArg (fun m : FiniteMeasure X => (m : Measure X) univ) h
    change ((μ : Measure X) + Measure.dirac x) univ = (0 : Measure X) univ at he
    simp [Measure.add_apply] at he
  let g (μ : FiniteMeasure X) : ℝ≥0 × ProbabilityMeasure X := ((μ + δ).mass, (μ + δ).normalize)
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro μ
    have h : Tendsto (fun ν : FiniteMeasure X => ν + δ) (𝓝 μ) (𝓝 (μ + δ)) :=
      tendsto_id.add tendsto_const_nhds
    exact h.mass.prodMk_nhds (FiniteMeasure.tendsto_normalize_of_tendsto h (hδ μ))
  have h_ind : Topology.IsInducing g := Topology.isInducing_iff_nhds.2 fun μ => by
    refine le_antisymm (hg.tendsto μ).le_comap ?_
    have h : Tendsto g (comap g (𝓝 (g μ))) (𝓝 (g μ)) := map_comap_le
    have hs : Tendsto (fun ν : FiniteMeasure X => ν + δ) (comap g (𝓝 (g μ))) (𝓝 (μ + δ)) :=
      FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass h.snd_nhds h.fst_nhds
    have ht : Tendsto id (comap g (𝓝 (g μ))) (𝓝 μ) := by
      apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
      intro f
      have hf := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hs f).sub_const
        (∫ x, f x ∂(δ : Measure X))
      simp only [FiniteMeasure.toMeasure_add,
        integral_add_measure (f.integrable _) (f.integrable (δ : Measure X)),
        add_sub_cancel_right] at hf
      exact hf
    simpa [Filter.Tendsto] using ht
  exact h_ind.firstCountableTopology

-- The compact set of finite measures is obtained as in mo-360993.
private lemma exists_signed_subsequence [TopologicalSpace.SeparableSpace X] (x : X)
    (S : Set (SignedMeasure X)) (a : ℕ → SignedMeasure X) (ha : ∀ n, a n ∈ S)
    (M : ℝ≥0∞) (hM : M < ⊤) (hmass : ∀ μ ∈ S, μ.totalVariation univ ≤ M)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε) :
    ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : X →ᵇ ℝ, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f)) := by
  let := finiteMeasure_firstCountable x
  obtain ⟨u, -, hu_pos, hu_lim⟩ : ∃ u : ℕ → ℝ≥0,
      StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  choose K hK htail using fun n => htight (u n) (by exact_mod_cast hu_pos n)
  let C := M.toNNReal
  let B : Set (FiniteMeasure X) := {μ | μ.mass ≤ C ∧ ∀ n, μ (K n)ᶜ ≤ u n}
  have hB : IsCompact B :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu_lim hK (Or.inl inferInstance)
  let p (n : ℕ) : FiniteMeasure X := ⟨(a n).toJordanDecomposition.posPart, inferInstance⟩
  let q (n : ℕ) : FiniteMeasure X := ⟨(a n).toJordanDecomposition.negPart, inferInstance⟩
  have hb (n : ℕ) (μ : FiniteMeasure X) (hμ : (μ : Measure X) ≤ (a n).totalVariation) : μ ∈ B := by
    refine ⟨?_, fun j => ?_⟩
    · apply ENNReal.coe_le_coe.mp
      rw [FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hM.ne]
      exact (hμ univ).trans (hmass _ (ha n))
    · apply ENNReal.coe_le_coe.mp
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (hμ _).trans (htail j _ (ha n))
  have hp (n : ℕ) : p n ∈ B := hb n _ (Measure.le_add_right le_rfl)
  have hq (n : ℕ) : q n ∈ B := hb n _ (Measure.le_add_left le_rfl)
  obtain ⟨⟨p₀, q₀⟩, -, φ, hφ, hlim⟩ :=
    (hB.prod hB).tendsto_subseq (x := fun n => (p n, q n)) (fun n => ⟨hp n, hq n⟩)
  refine ⟨(p₀ : Measure X).toSignedMeasure - (q₀ : Measure X).toSignedMeasure, φ, hφ, fun f => ?_⟩
  rw [evaluate_sub_measures]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim.fst_nhds f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim.snd_nhds f)

private lemma norm_evaluate_le (μ : SignedMeasure X) (f : X →ᵇ ℝ) {U : Set X}
    (hU : MeasurableSet U) (hf : ∀ x ∉ U, f x = 0) :
    ‖evaluate μ f‖ ≤ μ.totalVariation.real U * ‖f‖ := by
  have hpart (ν : Measure X) [IsFiniteMeasure ν] :
      ‖∫ x, f x ∂ν‖ ≤ ν.real U * ‖f‖ := by
    have hi : U.indicator (⇑f) = ⇑f := indicator_eq_self.2 (fun x hx => by
      by_contra hb
      exact hx (hf x hb))
    calc
      ‖∫ x, f x ∂ν‖ = ‖∫ x, U.indicator f x ∂ν‖ := by rw [hi]
      _ = ‖∫ x in U, f x ∂ν‖ := by rw [integral_indicator hU]
      _ ≤ ν.real U * ‖f‖ := by
        simpa only [measureReal_restrict_apply_univ] using f.norm_integral_le_mul_norm (ν.restrict U)
  unfold evaluate SignedMeasure.totalVariation
  rw [measureReal_add_apply, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hpart _) (hpart _))

private def evaluationCLM (μ : SignedMeasure X) : (X →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := evaluate μ
      map_add' := fun f g => by
        simp only [evaluate, BoundedContinuousFunction.coe_add, Pi.add_apply]
        rw [integral_add (f.integrable _) (g.integrable μ.toJordanDecomposition.posPart),
          integral_add (f.integrable _) (g.integrable μ.toJordanDecomposition.negPart)]
        ring
      map_smul' := fun c f => by
        simp only [evaluate, BoundedContinuousFunction.coe_smul, integral_smul, RingHom.id_apply,
          smul_sub] }
    (μ.totalVariation.real univ) (fun f => norm_evaluate_le μ f MeasurableSet.univ (by simp))

private lemma integral_ge_of_eq_one (ν : Measure X) [IsFiniteMeasure ν]
    {P U : Set X} (hP : MeasurableSet P) (hU : MeasurableSet U) (hPU : P ⊆ U)
    (f : X →ᵇ ℝ) (hf : ‖f‖ ≤ 1) (h1 : ∀ x ∈ P, f x = 1) (h0 : ∀ x ∉ U, f x = 0) :
    2 * ν.real P - ν.real U ≤ ∫ x, f x ∂ν := by
  let p := P.indicator (fun _ : X => (2 : ℝ))
  let u := U.indicator (fun _ : X => (1 : ℝ))
  have hp : Integrable p ν := (integrable_const 2).indicator hP
  have hu : Integrable u ν := (integrable_const 1).indicator hU
  calc
    2 * ν.real P - ν.real U = ∫ x, (p x - u x) ∂ν := by
      rw [integral_sub hp hu]
      simp [p, u, hP, hU, smul_eq_mul, mul_comm]
    _ ≤ ∫ x, f x ∂ν := by
      apply integral_mono (hp.sub hu) (f.integrable ν)
      intro x
      change p x - u x ≤ f x
      by_cases hx : x ∈ U
      · by_cases hx' : x ∈ P
        · norm_num [p, u, hx, hx', h1 x hx']
        · simpa [p, u, hx, hx'] using (abs_le.mp ((f.norm_coe_le_norm x).trans hf)).1
      · have hx' : x ∉ P := fun h => hx (hPU h)
        simp [p, u, hx, hx', h0 x hx]

-- Compact subsets of the positive and negative Hahn sets give a continuous test for variation.
private lemma exists_large_evaluate [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (μ : SignedMeasure X) {U : Set X} (hU : IsOpen U) {c : ℝ}
    (hc : c < μ.totalVariation.real U) :
    ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ (∀ x ∉ U, f x = 0) ∧ c < evaluate μ f := by
  let p := μ.toJordanDecomposition.posPart
  let q := μ.toJordanDecomposition.negPart
  have : IsFiniteMeasure p := inferInstanceAs (IsFiniteMeasure μ.toJordanDecomposition.posPart)
  have : IsFiniteMeasure q := inferInstanceAs (IsFiniteMeasure μ.toJordanDecomposition.negPart)
  obtain ⟨A, hA, hpA, hqA⟩ := μ.toJordanDecomposition.mutuallySingular
  change p A = 0 at hpA
  change q Aᶜ = 0 at hqA
  let η := (μ.totalVariation.real U - c) / 8
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨P, hP, hPc, hPm⟩ := (hU.measurableSet.inter hA.compl).exists_isCompact_lt_add
    (μ := p) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨Q, hQ, hQc, hQm⟩ := (hU.measurableSet.inter hA).exists_isCompact_lt_add
    (μ := q) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne'
  have hpU : p.real U < p.real P + η := by
    rw [measure_inter_conull (by simpa only [compl_compl] using hpA)] at hPm
    have h := ENNReal.toReal_strict_mono (by finiteness) hPm
    simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hη.le] using h
  have hqU : q.real U < q.real Q + η := by
    rw [measure_inter_conull hqA] at hQm
    have h := ENNReal.toReal_strict_mono (by finiteness) hQm
    simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hη.le] using h
  have hPU : P ⊆ U := hP.trans inter_subset_left
  have hQU : Q ⊆ U := hQ.trans inter_subset_left
  have hPQ : Disjoint P Q := disjoint_left.2 fun _ hx hy => (hP hx).2 (hQ hy).2
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed
    (hQc.isClosed.union hU.isClosed_compl) hPc.isClosed
    (disjoint_union_left.2 ⟨hPQ.symm, (disjoint_compl_right_iff_subset.2 hPU).symm⟩)
  obtain ⟨k, hk0, hk1, hk⟩ := exists_continuous_zero_one_of_isClosed
    (hPc.isClosed.union hU.isClosed_compl) hQc.isClosed
    (disjoint_union_left.2 ⟨hPQ, (disjoint_compl_right_iff_subset.2 hQU).symm⟩)
  have habs (x : X) : ‖g x - k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hg x).1, (hk x).2], by linarith [(hg x).2, (hk x).1]⟩
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g x - k x)
    (g.continuous.sub k.continuous) 1 habs
  have hf : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 habs
  have hf0 : ∀ x ∉ U, f x = 0 := by
    intro x hx
    change g x - k x = 0
    rw [hg0 (Or.inr hx), hk0 (Or.inr hx)]
    simp
  have hfP : ∀ x ∈ P, f x = 1 := by
    intro x hx
    change g x - k x = 1
    rw [hg1 hx, hk0 (Or.inl hx)]
    simp
  have hfQ : ∀ x ∈ Q, (-f) x = 1 := by
    intro x hx
    change -(g x - k x) = 1
    rw [hg0 (Or.inl hx), hk1 hx]
    simp
  have hpint := integral_ge_of_eq_one p hPc.measurableSet hU.measurableSet hPU f hf hfP hf0
  have hqint := integral_ge_of_eq_one q hQc.measurableSet hU.measurableSet hQU (-f) (by simpa)
    hfQ (fun x hx => by simp [hf0 x hx])
  simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hqint
  have htotal : μ.totalVariation.real U = p.real U + q.real U := measureReal_add_apply
  refine ⟨f, hf, hf0, ?_⟩
  change c < (∫ x, f x ∂p) - (∫ x, f x ∂q)
  dsimp [η] at hpU hqU
  linarith

private lemma uniform_mass [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : Set (SignedMeasure X))
    (h : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
      ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : X →ᵇ ℝ, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f))) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M := by
  have hpoint (f : X →ᵇ ℝ) : ∃ C : ℝ, ∀ μ : S, ‖evaluate μ.1 f‖ ≤ C := by
    by_contra hC
    have hn (n : ℕ) : ∃ μ : S, (n : ℝ) < ‖evaluate μ.1 f‖ := by
      by_contra! hle
      exact hC ⟨n, hle⟩
    choose a ha using hn
    obtain ⟨μ, φ, hφ, hlim⟩ := h (fun n => (a n).1) (fun n => (a n).2)
    obtain ⟨C, hC⟩ := (hlim f).norm.bddAbove_range
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle : ‖evaluate (a (φ n)).1 f‖ ≤ C := hC (mem_range_self n)
    have hcast : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.le_apply (x := n)
    exact (hn.trans_le hcast).not_ge ((ha (φ n)).le.trans hle)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun μ : S => evaluationCLM μ.1) hpoint
  refine ⟨ENNReal.ofReal (max C 0), ENNReal.ofReal_lt_top, fun μ hμ => ?_⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  by_contra! hlt
  obtain ⟨f, hf, -, hf_large⟩ := exists_large_evaluate μ isOpen_univ hlt
  have hop := (evaluationCLM μ).le_opNorm f
  change ‖evaluate μ f‖ ≤ ‖evaluationCLM μ‖ * ‖f‖ at hop
  have hnorm := hC ⟨μ, hμ⟩
  have hle : ‖evaluationCLM μ‖ * ‖f‖ ≤ C := by
    calc
      _ ≤ ‖evaluationCLM μ‖ * 1 := mul_le_mul_of_nonneg_left hf (norm_nonneg (evaluationCLM μ))
      _ ≤ C := by simpa using hnorm
  exact hf_large.not_ge ((le_abs_self _).trans (hop.trans (hle.trans (le_max_left _ _))))

-- Intersecting closed neighborhoods at scales tending to zero produces a compact set.
omit [BorelSpace X] in
private lemma tight_of_cthickenings [CompleteSpace X] (S : Set (SignedMeasure X))
    (h : ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ μ ∈ S, μ.totalVariation (Metric.cthickening r K)ᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε := by
  intro ε hε
  obtain ⟨r, -, hr, hr₀⟩ : ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧
      Tendsto r atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  let e (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-1 - (n : ℤ))
  have he (n : ℕ) : 0 < e n := ENNReal.zpow_pos (by norm_num) (by simp) _
  choose C hC hmeasure using fun n => h (r n) (hr n) (ε * e n) (ENNReal.mul_pos hε.ne' (he n).ne')
  let K := ⋂ n, Metric.cthickening (r n) (C n)
  have hK : IsCompact K := by
    apply TotallyBounded.isCompact_of_isClosed _ (isClosed_iInter fun _ => Metric.isClosed_cthickening)
    refine Metric.totallyBounded_iff.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ := (hr₀.eventually_lt_const (show 0 < δ / 2 by positivity)).exists
    obtain ⟨Z, hZ, hcover⟩ := Metric.totallyBounded_iff.1 (hC n).totallyBounded (δ / 2) (by positivity)
    refine ⟨Z, hZ, fun x hx => ?_⟩
    have hx' := Metric.cthickening_subset_thickening' (by positivity : 0 < δ / 2) hn (C n)
      (mem_iInter.1 hx n)
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx'
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover hy)
    refine mem_iUnion₂.2 ⟨z, hz, Metric.mem_ball.2 ?_⟩
    have hyz' := Metric.mem_ball.1 hyz
    linarith [dist_triangle x y z]
  refine ⟨K, hK, fun μ hμ => ?_⟩
  calc
    μ.totalVariation Kᶜ = μ.totalVariation (⋃ n, (Metric.cthickening (r n) (C n))ᶜ) := by simp [K]
    _ ≤ ∑' n, μ.totalVariation (Metric.cthickening (r n) (C n))ᶜ := measure_iUnion_le _
    _ ≤ ∑' n, ε * e n := ENNReal.tsum_le_tsum (fun n => hmeasure n μ hμ)
    _ = ε := by rw [ENNReal.tsum_mul_left, show (∑' n, e n) = 1 from ENNReal.tsum_two_zpow_neg_add_one,
      mul_one]

-- A failure of uniform concentration produces tests on uniformly separated regions.
private lemma exists_separated_tests [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : Set (SignedMeasure X)) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞}
    (h : ∀ C : Set X, IsCompact C → ∃ μ ∈ S, ε < μ.totalVariation (Metric.cthickening r C)ᶜ) :
    ∃ (a : ℕ → SignedMeasure X) (U : ℕ → Set X) (f : ℕ → X →ᵇ ℝ), (∀ n, a n ∈ S) ∧
      (∀ n, IsOpen (U n)) ∧ LocallyFinite U ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ n, ‖f n‖ ≤ 1) ∧ (∀ n x, x ∉ U n → f n x = 0) ∧
      (∀ n, ε.toReal < evaluate (a n) (f n)) := by
  have hstep (C : {K : Set X // IsCompact K}) : ∃ K μ, μ ∈ S ∧
      K ⊆ (Metric.cthickening r C.1)ᶜ ∧ IsCompact K ∧ ε < μ.totalVariation K := by
    obtain ⟨μ, hμ, hlarge⟩ := h C.1 C.2
    obtain ⟨K, hK, hKc, hKlarge⟩ := Metric.isClosed_cthickening.isOpen_compl.measurableSet
      |>.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hlarge
    exact ⟨K, μ, hμ, hK, hKc, hKlarge⟩
  choose R b hb hR hRc hlarge using hstep
  let C : ℕ → {K : Set X // IsCompact K} := Nat.rec ⟨∅, isCompact_empty⟩
    (fun _ C => ⟨C.1 ∪ R C, C.2.union (hRc C)⟩)
  let K (n : ℕ) := R (C n)
  let a (n : ℕ) := b (C n)
  have hC : Monotone (fun n => (C n).1) := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have hsep {i j : ℕ} (hij : i < j) {x y : X} (hx : x ∈ K i) (hy : y ∈ K j) : r < dist x y := by
    have hx' : x ∈ (C j).1 := hC (Nat.succ_le_of_lt hij) (Or.inr hx)
    by_contra! hxy
    exact (hR (C j) hy) (Metric.mem_cthickening_of_dist_le y x r _ hx' (by rwa [dist_comm]))
  let U (n : ℕ) := Metric.thickening (r / 4) (K n)
  have hnear (z : X) {i j : ℕ} (hi : (U i ∩ Metric.ball z (r / 4)).Nonempty)
      (hj : (U j ∩ Metric.ball z (r / 4)).Nonempty) : i = j := by
    rcases hi with ⟨x, hxi, hxz⟩
    rcases hj with ⟨y, hyj, hyz⟩
    obtain ⟨v, hvi, hxv⟩ := Metric.mem_thickening_iff.1 hxi
    obtain ⟨w, hwj, hyw⟩ := Metric.mem_thickening_iff.1 hyj
    have hxz' := Metric.mem_ball.1 hxz
    have hyz' := Metric.mem_ball.1 hyz
    have hvw : dist v w < r := by
      linarith [dist_triangle v x w, dist_triangle x z w, dist_triangle z y w,
        dist_comm v x, dist_comm z y]
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hsep hij hvi hwj).not_gt hvw).elim
    · exact hij
    · exact ((hsep hij hwj hvi).not_gt (by rwa [dist_comm])).elim
  have hloc : LocallyFinite U := by
    intro x
    refine ⟨Metric.ball x (r / 4), Metric.ball_mem_nhds x (by positivity), ?_⟩
    exact Set.Subsingleton.finite (fun _ hi _ hj => hnear x hi hj)
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact disjoint_left.2 fun x hxi hxj => hij
      (hnear x ⟨x, hxi, Metric.mem_ball_self (by positivity)⟩ ⟨x, hxj, Metric.mem_ball_self (by positivity)⟩)
  have htest (n : ℕ) : ∃ f : X →ᵇ ℝ, ‖f‖ ≤ 1 ∧ (∀ x ∉ U n, f x = 0) ∧
      ε.toReal < evaluate (a n) f := by
    apply exists_large_evaluate (a n) Metric.isOpen_thickening
    exact ENNReal.toReal_strict_mono (measure_ne_top _ _) ((hlarge (C n)).trans_le
      (measure_mono (Metric.self_subset_thickening (by positivity) (K n))))
  choose f hf hf₀ hfe using htest
  exact ⟨a, U, f, fun n => hb (C n), fun _ => Metric.isOpen_thickening, hloc, hd, hf, hf₀, hfe⟩

-- A compact set with small complement meets only finitely many of the regions.
private lemma exists_small_tail [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {U : ℕ → Set X} (hU : LocallyFinite U) (μ : SignedMeasure X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, μ.totalVariation.real (⋃ i ≥ N, U i) < δ := by
  obtain ⟨K, -, hK, hμ⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ.totalVariation)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'
  rw [← compl_eq_univ_sdiff] at hμ
  have hμ' : μ.totalVariation.real Kᶜ < δ := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hμ
  obtain ⟨N, hN⟩ := (hU.finite_nonempty_inter_compact hK).bddAbove
  refine ⟨N + 1, (measureReal_mono ?_).trans_lt hμ'⟩
  intro x hx hxK
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  have hle : i ≤ N := hN ⟨x, hxi, hxK⟩
  omega

-- At each point at most one summand contributes, including after any finite prefix is removed.
omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_summed_tests {U : ℕ → Set X} (hloc : LocallyFinite U)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (f : ℕ → X →ᵇ ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hf₀ : ∀ n x, x ∉ U n → f n x = 0) :
    ∃ g : X →ᵇ ℝ, ∀ n : ℕ,
      ‖g - ∑ j ∈ Finset.range n, f j‖ ≤ 1 ∧
      ∀ x ∉ ⋃ j ≥ n, U j, (g - ∑ j ∈ Finset.range n, f j) x = 0 := by
  classical
  let G (x : X) := ∑ᶠ i, f i x
  have hzero {x : X} {i j : ℕ} (hij : i ≠ j) (hx : x ∈ U j) : f i x = 0 :=
    hf₀ i x (fun hi => disjoint_left.1 (hd hij) hi hx)
  have hG {x : X} {j : ℕ} (hx : x ∈ U j) : G x = f j x :=
    finsum_eq_single _ j (fun i hij => hzero hij hx)
  have hG₀ {x : X} (hx : ∀ j, x ∉ U j) : G x = 0 := by
    simp [G, fun j => hf₀ j x (hx j)]
  have hGcont : Continuous G := continuous_finsum (fun j => (f j).continuous)
    (hloc.subset fun j x hx => by
      by_contra h
      exact hx (hf₀ j x h))
  have hGnorm (x : X) : ‖G x‖ ≤ 1 := by
    by_cases h : ∃ j, x ∈ U j
    · obtain ⟨j, hj⟩ := h
      rw [hG hj]
      exact ((f j).norm_coe_le_norm x).trans (hf j)
    · rw [hG₀ (fun j hj => h ⟨j, hj⟩), norm_zero]
      exact zero_le_one
  let g := BoundedContinuousFunction.ofNormedAddCommGroup G hGcont 1 hGnorm
  refine ⟨g, fun n => ?_⟩
  let R := g - ∑ j ∈ Finset.range n, f j
  have hR (x : X) : R x = 0 ∨ ∃ j, n ≤ j ∧ x ∈ U j ∧ R x = f j x := by
    change G x - (∑ i ∈ Finset.range n, f i) x = 0 ∨
      ∃ j, n ≤ j ∧ x ∈ U j ∧ G x - (∑ i ∈ Finset.range n, f i) x = f j x
    have hsum : (∑ j ∈ Finset.range n, f j) x = ∑ j ∈ Finset.range n, f j x :=
      map_sum (BoundedContinuousFunction.evalCLM ℝ x) f (Finset.range n)
    rw [hsum]
    by_cases h : ∃ j, x ∈ U j
    · obtain ⟨j, hj⟩ := h
      rw [hG hj]
      by_cases hjn : j < n
      · left
        rw [Finset.sum_eq_single j (fun i _ hij => hzero hij hj)
          (fun h => False.elim (h (Finset.mem_range.2 hjn))), sub_self]
      · right
        have hs : ∑ i ∈ Finset.range n, f i x = 0 := Finset.sum_eq_zero fun i hi =>
          hzero (j := j) (fun e => hjn (by simpa only [e] using Finset.mem_range.1 hi)) hj
        exact ⟨j, le_of_not_gt hjn, hj, by rw [hs, sub_zero]⟩
    · left
      rw [hG₀ (fun j hj => h ⟨j, hj⟩), Finset.sum_eq_zero (fun j _ => hf₀ j x (fun hj => h ⟨j, hj⟩)), sub_zero]
  constructor
  · apply (BoundedContinuousFunction.norm_le zero_le_one).2
    intro x
    rcases hR x with hx | ⟨j, -, -, hx⟩
    · change ‖R x‖ ≤ 1
      rw [hx, norm_zero]
      exact zero_le_one
    · change ‖R x‖ ≤ 1
      rw [hx]
      exact ((f j).norm_coe_le_norm x).trans (hf j)
  · intro x hx
    rcases hR x with h | ⟨j, hj, hxj, -⟩
    · exact h
    · exact (hx (mem_iUnion₂.2 ⟨j, hj, hxj⟩)).elim

-- This is the disjoint-support argument of Bogachev, Theorem 8.6.2. The subsequence is
-- chosen so the integral of each preceding finite sum and of the remaining tail is small.
private lemma not_narrow_convergent_of_large_evaluations
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (a : ℕ → SignedMeasure X) (μ : SignedMeasure X)
    (hlim : ∀ g : X →ᵇ ℝ, Tendsto (fun n => evaluate (a n) g) atTop (𝓝 (evaluate μ g)))
    (U : ℕ → Set X) (hopen : ∀ n, IsOpen (U n)) (hloc : LocallyFinite U)
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (f : ℕ → X →ᵇ ℝ) (hf : ∀ n, ‖f n‖ ≤ 1) (hf₀ : ∀ n x, x ∉ U n → f n x = 0)
    {c : ℝ} (hc : 0 < c) (hlarge : ∀ n, c < evaluate (a n) (f n)) : False := by
  let δ := c / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose N hN using fun σ : SignedMeasure X => exists_small_tail hloc σ hδ
  let T (k : ℕ) := ⋃ i ≥ k, U i
  have hT (k : ℕ) : MeasurableSet (T k) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hopen i).measurableSet
  have htail (σ : SignedMeasure X) (g : X →ᵇ ℝ) (hg : ‖g‖ ≤ 1)
      (hg₀ : ∀ x ∉ T (N σ), g x = 0) : ‖evaluate σ g‖ < δ := calc
    _ ≤ σ.totalVariation.real (T (N σ)) * ‖g‖ := norm_evaluate_le σ g (hT _) hg₀
    _ ≤ σ.totalVariation.real (T (N σ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hg measureReal_nonneg
    _ < δ := hN σ
  let L (n : ℕ) := evaluationCLM (a n) - evaluationCLM μ
  have hL (g : X →ᵇ ℝ) : Tendsto (fun n => L n g) atTop (𝓝 0) := by
    change Tendsto (fun n => evaluate (a n) g - evaluate μ g) atTop (𝓝 0)
    have hconst : Tendsto (fun _ : ℕ => evaluate μ g) atTop (𝓝 (evaluate μ g)) := tendsto_const_nhds
    simpa only [sub_self] using (hlim g).sub hconst
  have hnext (g : X →ᵇ ℝ) (b : ℕ) : ∃ k, b ≤ k ∧ ‖L k g‖ < δ := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((hL g).norm.eventually_lt_const (by simpa using hδ))
    exact ⟨max m b, le_max_right _ _, hm _ (le_max_left _ _)⟩
  choose next hnext_le hnext_small using hnext
  let st : ℕ → ℕ × (X →ᵇ ℝ) := Nat.rec (N μ, 0) (fun _ s =>
    let k := next s.2 s.1
    (max (k + 1) (N (a k)), s.2 + f k))
  let ψ (n : ℕ) := next (st n).2 (st n).1
  let F (n : ℕ) := (st n).2
  have hF (n : ℕ) : F (n + 1) = F n + f (ψ n) := rfl
  have hlo (n : ℕ) : max (ψ n + 1) (N (a (ψ n))) ≤ ψ (n + 1) :=
    hnext_le (st (n + 1)).2 (st (n + 1)).1
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (hlo n))
  have hμlo (n : ℕ) : N μ ≤ ψ n :=
    (hnext_le (st 0).2 (st 0).1).trans (hψ.monotone (Nat.zero_le n))
  have halo (n j : ℕ) (hj : n < j) : N (a (ψ n)) ≤ ψ j :=
    (le_max_right _ _).trans ((hlo n).trans (hψ.monotone (Nat.succ_le_of_lt hj)))
  have hprefix (n : ℕ) : F n = ∑ j ∈ Finset.range n, f (ψ j) := by
    induction n with
    | zero => simp [F, st]
    | succ n ih => rw [hF, Finset.sum_range_succ, ih]
  obtain ⟨g, hg⟩ := exists_summed_tests (U := U ∘ ψ) (hloc.comp_injective hψ.injective)
    (fun _ _ hij => hd (hψ.injective.ne hij)) (fun n => f (ψ n))
    (fun n => hf (ψ n)) (fun n => hf₀ (ψ n))
  let R (n : ℕ) := g - F (n + 1)
  have hR (n : ℕ) : ‖R n‖ ≤ 1 ∧ ∀ x ∉ ⋃ j ≥ n + 1, U (ψ j), R n x = 0 := by
    simpa only [R, hprefix, Function.comp_apply] using hg (n + 1)
  have hrest (σ : SignedMeasure X) (n : ℕ) (hσ : ∀ j, n < j → N σ ≤ ψ j) :
      ‖evaluate σ (R n)‖ < δ := by
    apply htail σ (R n) (hR n).1
    intro x hx
    apply (hR n).2 x
    intro hm
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hm
    exact hx (mem_iUnion₂.2 ⟨ψ j, hσ j hj, hxj⟩)
  have hdiag (n : ℕ) : ‖evaluate μ (f (ψ n))‖ < δ := by
    apply htail μ _ (hf (ψ n))
    intro x hx
    exact hf₀ (ψ n) x (fun hm => hx (mem_iUnion₂.2 ⟨ψ n, hμlo n, hm⟩))
  have hgap (n : ℕ) : c / 2 < L (ψ n) g := by
    have hp : ‖L (ψ n) (F n)‖ < δ := hnext_small (st n).2 (st n).1
    have hμ := hrest μ n (fun j _ => hμlo j)
    have ha := hrest (a (ψ n)) n (halo n)
    have heq : g = (F n + f (ψ n)) + R n := by
      rw [← hF]
      dsimp [R]
      abel
    have heq' := congrArg (L (ψ n)) heq
    rw [map_add, map_add] at heq'
    change L (ψ n) g = L (ψ n) (F n) + (evaluate (a (ψ n)) (f (ψ n)) - evaluate μ (f (ψ n))) +
      (evaluate (a (ψ n)) (R n) - evaluate μ (R n)) at heq'
    rw [Real.norm_eq_abs, abs_lt] at hp hμ ha
    have hμdiag := hdiag n
    rw [Real.norm_eq_abs, abs_lt] at hμdiag
    dsimp [δ] at hp hμ ha hμdiag
    linarith [hlarge (ψ n)]
  obtain ⟨n, hn⟩ := ((hL g).comp hψ.tendsto_atTop).eventually_lt_const
    (show 0 < c / 2 by positivity) |>.exists
  exact (hgap n).not_gt hn

private lemma uniform_tight [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : Set (SignedMeasure X))
    (h : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
      ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : X →ᵇ ℝ, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f))) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε := by
  apply tight_of_cthickenings S
  intro r hr ε hε
  by_contra! hfail
  obtain ⟨ν, _, hν⟩ := hfail ∅ isCompact_empty
  have hεtop : ε ≠ ⊤ := hν.ne_top
  obtain ⟨a, U, f, ha, hopen, hloc, hd, hf, hf₀, hlarge⟩ := exists_separated_tests S hr hfail
  obtain ⟨μ, φ, hφ, hlim⟩ := h a ha
  exact not_narrow_convergent_of_large_evaluations (fun n => a (φ n)) μ hlim
    (U ∘ φ) (fun n => hopen (φ n)) (hloc.comp_injective hφ.injective)
    (fun _ _ hij => hd (hφ.injective.ne hij)) (fun n => f (φ n))
    (fun n => hf (φ n)) (fun n => hf₀ (φ n)) (ENNReal.toReal_pos hε.ne' hεtop) (fun n => hlarge (φ n))

end
end OMA_mo_140760

open OMA_mo_140760

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  intro X _ _ _ _ _ S
  constructor
  · intro h
    exact ⟨uniform_mass S h, uniform_tight S h⟩
  · rintro ⟨⟨M, hM, hmass⟩, htight⟩ a ha
    cases isEmpty_or_nonempty X with
    | inl hX =>
      have hz (μ : SignedMeasure X) : μ = 0 := VectorMeasure.eq_zero_of_isEmpty μ
      exact ⟨0, id, strictMono_id, fun f => by simpa only [hz] using
        (tendsto_const_nhds (x := evaluate (0 : SignedMeasure X) f) (f := atTop))⟩
    | inr hX =>
      obtain ⟨x⟩ := hX
      exact exists_signed_subsequence x S a ha M hM hmass htight
