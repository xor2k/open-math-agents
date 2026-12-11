import OMAStatements.S_mo_140760
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_140760

namespace OMA.ProkhorovAux

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
private abbrev BC (X : Type) [TopologicalSpace X] := BoundedContinuousFunction X ℝ

private theorem signedIntegrable (μ : SignedMeasure X) (f : BC X) :
    μ.Integrable f := by
  change Integrable (⇑f) μ.variation
  rw [← SignedMeasure.totalVariation_eq_variation]
  exact f.integrable _

private theorem eval_measure_sub (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q]
    (f : BC X) :
    (∫ᵛ x, f x ∂<•(p.toSignedMeasure - q.toSignedMeasure)) =
      (∫ x, f x ∂p) - (∫ x, f x ∂q) := by
  rw [VectorMeasure.integral_sub_vectorMeasure
    (signedIntegrable p.toSignedMeasure f) (signedIntegrable q.toSignedMeasure f)]
  simp

private theorem eval_eq (μ : SignedMeasure X) (f : BC X) :
    evaluate μ f = ∫ᵛ x, f x ∂<•μ := by
  conv_rhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  exact (eval_measure_sub _ _ _).symm

private theorem eval_sub_measure (μ ν : SignedMeasure X) (f : BC X) :
    evaluate (μ - ν) f = evaluate μ f - evaluate ν f := by
  simp only [eval_eq]
  exact VectorMeasure.integral_sub_vectorMeasure (signedIntegrable μ f)
    (signedIntegrable ν f)

private theorem eval_add_fun (μ : SignedMeasure X) (f g : BC X) :
    evaluate μ (f + g) = evaluate μ f + evaluate μ g := by
  unfold evaluate
  simp only [BoundedContinuousFunction.coe_add,
    Pi.add_apply]
  rw [integral_add (f.integrable _) (g.integrable _),
    integral_add (f.integrable _) (g.integrable _)]
  ring

private theorem eval_sub_fun (μ : SignedMeasure X) (f g : BC X) :
    evaluate μ (f - g) = evaluate μ f - evaluate μ g := by
  unfold evaluate
  simp only [BoundedContinuousFunction.coe_sub,
    Pi.sub_apply]
  rw [integral_sub (f.integrable _) (g.integrable _),
    integral_sub (f.integrable _) (g.integrable _)]
  ring

omit [BorelSpace X] in
private theorem eval_smul_fun (μ : SignedMeasure X) (c : ℝ) (f : BC X) :
    evaluate μ (c • f) = c • evaluate μ f := by
  unfold evaluate
  simp only [BoundedContinuousFunction.coe_smul, integral_smul, smul_sub]

omit [MetricSpace X] [BorelSpace X] in
private theorem integral_of_zero_off (μ : Measure X) {f : X → ℝ} {U : Set X}
    (hU : MeasurableSet U) (hf : ∀ x ∉ U, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in U, f x ∂μ := by
  rw [← integral_indicator hU]
  congr 1
  funext x
  by_cases hx : x ∈ U <;> simp [hx, hf]

omit [BorelSpace X] in
private theorem eval_bound (μ : SignedMeasure X) (f : BC X) {U : Set X} {C : ℝ}
    (hU : MeasurableSet U) (hf : ∀ x ∉ U, f x = 0) (hb : ∀ x ∈ U, ‖f x‖ ≤ C) :
    ‖evaluate μ f‖ ≤ C * μ.totalVariation.real U := by
  unfold evaluate
  rw [integral_of_zero_off μ.toJordanDecomposition.posPart hU hf,
    integral_of_zero_off μ.toJordanDecomposition.negPart hU hf,
    SignedMeasure.totalVariation, measureReal_add_apply, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb)
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb))

private theorem eval_dist (μ : SignedMeasure X) (f g : BC X) {F : Set X}
    (hF : MeasurableSet F) (he : EqOn f g F)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖evaluate μ f - evaluate μ g‖ ≤ 2 * μ.totalVariation.real Fᶜ := by
  rw [← eval_sub_fun]
  apply eval_bound μ _ hF.compl
  · intro x hx
    change f x - g x = 0
    exact sub_eq_zero.mpr (he (by simpa using hx))
  · intro x _
    change ‖f x - g x‖ ≤ _
    exact (norm_sub_le _ _).trans (by linarith [hf x, hg x])

private theorem integral_approx (p : Measure X) [IsFiniteMeasure p] (f : BC X)
    {A U : Set X} {c : ℝ} (hA : MeasurableSet A) (hU : MeasurableSet U) (hAU : A ⊆ U)
    (hzero : ∀ x ∉ U, f x = 0) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∀ x ∈ A, f x = c) :
    ‖(∫ x, f x ∂p) - p.real A * c‖ ≤ p.real U - p.real A := by
  have he : (∫ x in A, f x ∂p) = p.real A * c := by
    rw [setIntegral_congr_fun hA hc, setIntegral_const, smul_eq_mul]
  rw [integral_of_zero_off _ hU hzero, ← he,
    ← setIntegral_sdiff hA (f.integrable p).integrableOn hAU]
  simpa only [one_mul, measureReal_sdiff hAU hA (measure_ne_top p U)] using
    (norm_setIntegral_le_of_norm_le_const (μ := p) (s := U \ A)
      (f := ⇑f) (C := 1) (measure_lt_top _ _) (fun x _ => hb x))

omit [MetricSpace X] [BorelSpace X] in
private theorem totalVariation_add_le (μ ν : SignedMeasure X) (s : Set X) :
    (μ + ν).totalVariation s ≤ μ.totalVariation s + ν.totalVariation s := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_add_le s

omit [MetricSpace X] [BorelSpace X] in
private theorem totalVariation_real_sub_ge (μ ν : SignedMeasure X) (s : Set X) :
    ν.totalVariation.real s - μ.totalVariation.real s ≤ (ν - μ).totalVariation.real s := by
  have h1 : ν.totalVariation s ≤ (ν - μ).totalVariation s + μ.totalVariation s := by
    simpa [sub_add_cancel] using totalVariation_add_le (ν - μ) μ s
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  change ν.totalVariation.real s ≤ (ν - μ).totalVariation.real s + μ.totalVariation.real s at h2
  linarith

omit [MetricSpace X] [BorelSpace X] in
private theorem finite_as_smul [Nonempty X] (a : FiniteMeasure X) (ha : a.mass ≠ 0) :
    (a : Measure X) = (a.mass : ℝ≥0∞) • (a.normalize : Measure X) := by
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    a.normalize_eq_of_nonzero ((a.mass_nonzero_iff).mp ha), ← ENNReal.coe_mul]
  congr 1
  field_simp

private theorem finite_subseq [TopologicalSpace.SeparableSpace X]
    (a : ℕ → FiniteMeasure X) (M : ℝ≥0∞) (hM : M < ⊤)
    (hm : ∀ n, (a n : Measure X) univ ≤ M)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, (a n : Measure X) Kᶜ ≤ ε) :
    ∃ (b : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 b) := by
  have ha (n : ℕ) : (a n).mass ∈ Icc 0 M.toNNReal := by
    refine ⟨zero_le, ENNReal.coe_le_coe.mp ?_⟩
    rw [FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hM.ne]
    exact hm n
  obtain ⟨L, -, φ, hφ, hL⟩ := isCompact_Icc.isSeqCompact ha
  by_cases hz : L = 0
  · refine ⟨0, φ, hφ, FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_⟩
    simp only [FiniteMeasure.toMeasure_zero, integral_zero_measure]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun n => ‖f‖ * ((a (φ n)).mass : ℝ)) atTop (𝓝 0) := by
      have hv : Tendsto (fun z : ℝ≥0 => (z : ℝ)) (𝓝 L) (𝓝 (L : ℝ)) :=
        continuous_subtype_val.continuousAt
      have hh := (hv.comp hL).const_mul ‖f‖
      simpa only [Function.comp_apply, hz, NNReal.coe_zero, mul_zero] using hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
    have he : (a (φ n) : Measure X).real univ = ((a (φ n)).mass : ℝ) := by
      rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
      rfl
    rw [← he]
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have he : ∀ᶠ n in atTop, L / 2 < (a (φ n)).mass :=
    (tendsto_order.mp hL).1 _ (half_lt_self (pos_of_ne_zero hz))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let ψ (n : ℕ) := φ (N + n)
  have hψ : StrictMono ψ := hφ.comp (fun i j hij => Nat.add_lt_add_left hij N)
  have hmass (n : ℕ) : L / 2 < (a (ψ n)).mass :=
    hN _ (Nat.le_add_right _ _)
  have hpos : 0 < L / 2 := by positivity
  have hne (n : ℕ) : (a (ψ n)).mass ≠ 0 := (hpos.trans (hmass n)).ne'
  let : Nonempty X := by
    by_contra! h
    have hh : (a (ψ 0) : Measure X) univ = 0 := by rw [Set.eq_empty_of_isEmpty univ, measure_empty]
    exact hne 0 (by exact_mod_cast (FiniteMeasure.ennreal_mass (μ := a (ψ 0))).trans hh)
  let p (n : ℕ) := (a (ψ n)).normalize
  have ht' : IsTightMeasureSet {m : Measure X | ∃ ν ∈ range p, (ν : Measure X) = m} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    have hpos' : (0 : ℝ≥0∞) < ↑(L / 2) := by exact_mod_cast hpos
    obtain ⟨K, hK, h⟩ := ht (↑(L / 2) * ε) (ENNReal.mul_pos hpos'.ne' hε.ne')
    refine ⟨K, hK, ?_⟩
    rintro m ⟨_, ⟨n, rfl⟩, rfl⟩
    have hm' := h (ψ n)
    rw [finite_as_smul (a (ψ n)) (hne n), Measure.smul_apply, smul_eq_mul] at hm'
    have hh : (↑(L / 2) : ℝ≥0∞) * (p n : Measure X) Kᶜ ≤ ↑(L / 2) * ε := by
      calc (↑(L / 2) : ℝ≥0∞) * (p n : Measure X) Kᶜ
        _ ≤ ↑(a (ψ n)).mass * (p n : Measure X) Kᶜ := by gcongr; exact (hmass n).le
        _ ≤ ↑(L / 2) * ε := hm'
    have ht : (↑(L / 2) : ℝ≥0∞)⁻¹ * (↑(L / 2) * (p n : Measure X) Kᶜ) ≤
        (↑(L / 2) : ℝ≥0∞)⁻¹ * (↑(L / 2) * ε) := by gcongr
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hpos'.ne' ENNReal.coe_ne_top, one_mul] using ht
  have hc := isCompact_closure_of_isTightMeasureSet ht'
  obtain ⟨P, -, θ, hθ, hP⟩ := hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
  refine ⟨L • P.toFiniteMeasure, ψ ∘ θ, hψ.comp hθ,
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_⟩
  have hl' : Tendsto (fun n => ((a (ψ (θ n))).mass : ℝ)) atTop (𝓝 (L : ℝ)) := by
    have hi : StrictMono (fun n : ℕ => N + θ n) := fun i j hij => Nat.add_lt_add_left (hθ hij) N
    exact continuous_subtype_val.continuousAt.tendsto.comp (hL.comp hi.tendsto_atTop)
  have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP f
  convert hl'.mul hp using 1
  · funext n
    change (∫ x, f x ∂(a (ψ (θ n)) : Measure X)) =
      ((a (ψ (θ n))).mass : ℝ) * ∫ x, f x ∂(p (θ n) : Measure X)
    conv_lhs => rw [finite_as_smul _ (hne (θ n)), integral_smul_measure]
    rfl
  · rw [FiniteMeasure.toMeasure_smul]
    change 𝓝 (∫ x, f x ∂(L : ℝ≥0∞) • (P : Measure X)) = _
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

private theorem signed_subseq [TopologicalSpace.SeparableSpace X]
    (a : ℕ → SignedMeasure X) (M : ℝ≥0∞) (hM : M < ⊤)
    (hm : ∀ n, (a n).totalVariation univ ≤ M)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, (a n).totalVariation Kᶜ ≤ ε) :
    ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : BC X, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f)) := by
  let p (n : ℕ) : FiniteMeasure X := ⟨(a n).toJordanDecomposition.posPart, inferInstance⟩
  let q (n : ℕ) : FiniteMeasure X := ⟨(a n).toJordanDecomposition.negPart, inferInstance⟩
  have hp (n : ℕ) (s : Set X) : (p n : Measure X) s ≤ (a n).totalVariation s := by
    change (a n).toJordanDecomposition.posPart s ≤
      ((a n).toJordanDecomposition.posPart + (a n).toJordanDecomposition.negPart) s
    rw [Measure.add_apply]
    exact le_self_add
  have hq (n : ℕ) (s : Set X) : (q n : Measure X) s ≤ (a n).totalVariation s := by
    change (a n).toJordanDecomposition.negPart s ≤
      ((a n).toJordanDecomposition.posPart + (a n).toJordanDecomposition.negPart) s
    rw [Measure.add_apply]
    exact le_add_self
  obtain ⟨P, φ, hφ, hP⟩ := finite_subseq p M hM (fun n => (hp n _).trans (hm n))
    (fun ε hε => let ⟨K, hK, h⟩ := ht ε hε; ⟨K, hK, fun n => (hp n _).trans (h n)⟩)
  obtain ⟨Q, ψ, hψ, hQ⟩ := finite_subseq (q ∘ φ) M hM
    (fun n => (hq (φ n) _).trans (hm (φ n)))
    (fun ε hε => let ⟨K, hK, h⟩ := ht ε hε; ⟨K, hK, fun n => (hq (φ n) _).trans (h (φ n))⟩)
  refine ⟨(P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure,
    φ ∘ ψ, hφ.comp hψ, fun f => ?_⟩
  rw [eval_eq, eval_measure_sub]
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hP f).comp hψ.tendsto_atTop).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hQ f)

private theorem tail_real (μ : Measure X) [IsFiniteMeasure μ] {V : ℕ → Set X}
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = univ) :
    Tendsto (fun n => μ.real (V n)ᶜ) atTop (𝓝 0) := by
  have he : (⋂ n, (V n)ᶜ) = ∅ := by rw [← compl_iUnion, hu, compl_univ]
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (ho n).measurableSet.compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.mpr (hm hij)) ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  have h1 : Tendsto (fun n => (μ (V n)ᶜ).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [Measure.real, ENNReal.toReal_zero] using h1

variable [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

private theorem eval_witness (μ : SignedMeasure X) {U : Set X} (hU : IsOpen U)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : BC X, (∀ x ∉ U, f x = 0) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      μ.totalVariation.real U < evaluate μ f + δ := by
  let j := μ.toJordanDecomposition
  let p := j.posPart
  let q := j.negPart
  let N := j.mutuallySingular.nullSet
  have hN : MeasurableSet N := j.mutuallySingular.measurableSet_nullSet
  have hδ' : ENNReal.ofReal (δ / 4) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨A, hA, ⟨-, hAc⟩, hAp⟩ :=
    (innerRegular_isCompact_isClosed_measurableSet_of_finite p).exists_subset_lt_add
      ⟨isCompact_empty, isClosed_empty⟩ (hU.measurableSet.diff hN)
      (measure_ne_top _ _) hδ'
  obtain ⟨B, hB, ⟨-, hBc⟩, hBq⟩ :=
    (innerRegular_isCompact_isClosed_measurableSet_of_finite q).exists_subset_lt_add
      ⟨isCompact_empty, isClosed_empty⟩ (hU.measurableSet.inter hN)
      (measure_ne_top _ _) hδ'
  have hAreal : p.real U < p.real A + δ / 4 := by
    rw [measure_sdiff_null j.mutuallySingular.measure_nullSet] at hAp
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr hAp
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top p A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show 0 ≤ δ / 4 by positivity)] using hh
  have hBreal : q.real U < q.real B + δ / 4 := by
    rw [measure_inter_conull j.mutuallySingular.measure_compl_nullSet] at hBq
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr hBq
    simpa [Measure.real, ENNReal.toReal_add (measure_ne_top q B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (show 0 ≤ δ / 4 by positivity)] using hh
  have hAU : A ⊆ U := fun _ hx => (hA hx).1
  have hBU : B ⊆ U := fun _ hx => (hB hx).1
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ xa xb => (hA xa).2 (hB xb).2
  obtain ⟨g, hg0, hg1, hg⟩ := exists_bounded_zero_one_of_closed
    (hU.isClosed_compl.union hBc) hAc
    (Set.disjoint_left.mpr fun _ hx ha => hx.elim (fun h => h (hAU ha))
      (fun hb => Set.disjoint_left.mp hd ha hb))
  obtain ⟨k, hk0, hk1, hk⟩ := exists_bounded_zero_one_of_closed
    (hU.isClosed_compl.union hAc) hBc
    (Set.disjoint_left.mpr fun _ hx hb => hx.elim (fun h => h (hBU hb))
      (fun ha => Set.disjoint_left.mp hd ha hb))
  let f := g - k
  have hf0 : ∀ x ∉ U, f x = 0 := by
    intro x hx
    change g x - k x = 0
    rw [hg0 (Or.inl hx), hk0 (Or.inl hx)]
    exact sub_zero 0
  have hfb : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    change ‖g x - k x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hg x).1, (hk x).2], by linarith [(hg x).2, (hk x).1]⟩
  have hfA : ∀ x ∈ A, f x = 1 := by
    intro x hx
    change g x - k x = 1
    rw [hg1 hx, hk0 (Or.inr hx)]
    norm_num
  have hfB : ∀ x ∈ B, f x = -1 := by
    intro x hx
    change g x - k x = -1
    rw [hg0 (Or.inr hx), hk1 hx]
    norm_num
  have hp := integral_approx p f hAc.measurableSet hU.measurableSet hAU hf0 hfb hfA
  have hq := integral_approx q f hBc.measurableSet hU.measurableSet hBU hf0 hfb hfB
  have hp' := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hp)).1
  have hq' := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hq)).2
  refine ⟨f, hf0, hfb, ?_⟩
  rw [SignedMeasure.totalVariation, measureReal_add_apply]
  change p.real U + q.real U < (∫ x, f x ∂p) - (∫ x, f x ∂q) + δ
  linarith

private noncomputable def evaluateCLM (μ : SignedMeasure X) : BC X →L[ℝ] ℝ :=
  (⟨⟨evaluate μ, eval_add_fun μ⟩, eval_smul_fun μ⟩ : BC X →ₗ[ℝ] ℝ).mkContinuous
    (μ.totalVariation.real univ) (fun f => by
      rw [mul_comm]
      exact eval_bound μ f MeasurableSet.univ (by simp) (fun x _ => f.norm_coe_le_norm x))

private theorem variation_le_norm (μ : SignedMeasure X) :
    μ.totalVariation.real univ ≤ ‖evaluateCLM μ‖ := by
  by_contra! h
  obtain ⟨f, -, hf, hv⟩ := eval_witness μ isOpen_univ
    (μ.totalVariation.real univ - ‖evaluateCLM μ‖) (sub_pos.mpr h)
  have he : ‖evaluate μ f‖ ≤ ‖evaluateCLM μ‖ := by
    calc
      _ ≤ ‖evaluateCLM μ‖ * ‖f‖ := (evaluateCLM μ).le_opNorm f
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg (evaluateCLM μ)) ((BoundedContinuousFunction.norm_le
        zero_le_one).mpr hf)
  linarith [le_trans (le_abs_self (evaluate μ f)) (by simpa only [Real.norm_eq_abs] using he)]

private theorem mass_bound (S : Set (SignedMeasure X))
    (h : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
      ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : BC X, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f))) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M := by
  classical
  have hb (f : BC X) : ∃ C : ℝ, ∀ s : S, ‖evaluateCLM s.val f‖ ≤ C := by
    by_contra! H
    choose a ha using fun n : ℕ => H n
    obtain ⟨μ, φ, hφ, hlim⟩ := h (fun n => (a n).val) fun n => (a n).property
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim f) 1 zero_lt_one
    obtain ⟨n, hn⟩ := exists_nat_gt (‖evaluate μ f‖ + 1)
    let k := max N n
    have hk := hN k (le_max_left _ _)
    rw [dist_eq_norm] at hk
    have ht := norm_sub_le (evaluate (a (φ k)).val f - evaluate μ f) (-evaluate μ f)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    have hk' : (n : ℝ) ≤ φ k := by
      exact_mod_cast (le_max_right N n).trans (hφ.id_le k)
    have hh := ha (φ k)
    change (φ k : ℝ) < ‖evaluate (a (φ k)).val f‖ at hh
    linarith
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun s : S => evaluateCLM s.val) hb
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun μ hμ => ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ.totalVariation univ)]
  exact ENNReal.ofReal_le_ofReal ((variation_le_norm μ).trans (hC ⟨μ, hμ⟩))

private theorem no_escape {V : ℕ → Set X} (ho : ∀ n, IsOpen (V n))
    (hm : Monotone V) (hu : ⋃ n, V n = univ) (a : ℕ → SignedMeasure X)
    (ha : ∀ f : BC X, Tendsto (fun n => evaluate (a n) f) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n, (a n).totalVariation.real (closure (V n))ᶜ ≤ ε := by
  classical
  by_contra! h
  have hcover (x : X) : ∃ n, x ∈ V n := by
    apply mem_iUnion.mp
    rw [hu]
    exact mem_univ x
  have step (s : ℕ × BC X) :
      ∃ (j m : ℕ) (f : BC X), s.1 ≤ j ∧ j < m ∧
        ‖evaluate (a j) s.2‖ < ε / 8 ∧
        (a j).totalVariation.real (V m)ᶜ < ε / 8 ∧
        (∀ x ∉ (closure (V j))ᶜ ∩ V m, f x = 0) ∧
        (∀ x, ‖f x‖ ≤ 1) ∧ 3 * ε / 4 < evaluate (a j) f := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha s.2) (ε / 8) (by positivity)
    let j := max s.1 N
    have hj := hN j (le_max_right _ _)
    rw [dist_zero_right] at hj
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tail_real (a j).totalVariation ho hm hu)).2 (ε / 8) (by positivity))
    let m := max M (j + 1)
    have htail := hM m (le_max_left _ _)
    let U := (closure (V j))ᶜ ∩ V m
    obtain ⟨f, hf, hb, hv⟩ := eval_witness (a j)
      ((isClosed_closure (s := V j)).isOpen_compl.inter (ho m)) (ε / 8) (by positivity)
    have hsub : (closure (V j))ᶜ ⊆ U ∪ (V m)ᶜ := by
      intro x hx
      by_cases hx' : x ∈ V m
      · exact Or.inl ⟨hx, hx'⟩
      · exact Or.inr hx'
    have hbd := (measureReal_mono (μ := (a j).totalVariation) hsub).trans
      (measureReal_union_le (μ := (a j).totalVariation) U (V m)ᶜ)
    refine ⟨j, m, f, le_max_left _ _, ?_, hj, htail, hf, hb, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
    · linarith [h j]
  choose j m f hj hm' hsmall htail hf hb hbig using step
  let st : ℕ → ℕ × BC X := Nat.rec (0, 0) (fun _ s => (m s, s.2 + f s))
  have hs : StrictMono (fun n => (st n).1) := strictMono_nat_of_lt_succ fun n =>
    (hj (st n)).trans_lt (hm' (st n))
  have hsle (n : ℕ) : (st n).1 ≤ j (st n) := hj (st n)
  have hg (n : ℕ) : (∀ x ∉ V (st n).1, (st n).2 x = 0) ∧
      (∀ x, ‖(st n).2 x‖ ≤ 1) := by
    induction n with
    | zero => simp [st]
    | succ n ih =>
      change (∀ x ∉ V (m (st n)), ((st n).2 + f (st n)) x = 0) ∧
        (∀ x, ‖((st n).2 + f (st n)) x‖ ≤ 1)
      refine ⟨fun x hx => ?_, fun x => ?_⟩
      · change (st n).2 x + f (st n) x = 0
        rw [ih.1 x (fun hx' => hx (hm (hs.monotone (Nat.le_succ n)) hx')),
          hf (st n) x (fun hx' => hx hx'.2), add_zero]
      · change ‖(st n).2 x + f (st n) x‖ ≤ 1
        by_cases hx : x ∈ V (st n).1
        · rw [hf (st n) x (fun hx' => hx'.1 (subset_closure (hm (hsle n) hx))), add_zero]
          exact ih.2 x
        · rw [ih.1 x hx, zero_add]
          exact hb (st n) x
  have hstable (n k : ℕ) (hnk : n ≤ k) :
      EqOn (st k).2 (st n).2 (closure (V (st n).1)) := by
    induction k, hnk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hnk ih =>
      intro x hx
      change (st k).2 x + f (st k) x = (st n).2 x
      rw [hf (st k) x (fun hh => hh.1
        (closure_mono (hm ((hs.monotone hnk).trans (hsle k))) hx)), add_zero, ih hx]
  let g (x : X) := (st (Nat.find (hcover x))).2 x
  have hglue (n : ℕ) : EqOn g (st n).2 (closure (V (st n).1)) := by
    intro x hx
    let i := Nat.find (hcover x)
    change (st i).2 x = (st n).2 x
    by_cases hn : n ≤ i
    · exact hstable n i hn hx
    · exact (hstable i n (le_of_not_ge hn)
        (subset_closure (hm (hs.id_le i) (Nat.find_spec (hcover x))))).symm
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨n, hn⟩ := hcover x
    apply (st n).2.continuous.continuousAt.congr
    filter_upwards [(ho (st n).1).mem_nhds (hm (hs.id_le n) hn)] with y hy
    exact (hglue n (subset_closure hy)).symm
  let G := BoundedContinuousFunction.ofNormedAddCommGroup g hgc 1
    (fun x => (hg (Nat.find (hcover x))).2 x)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ha G) (ε / 4) (by positivity)
  have hindex : N ≤ j (st N) := (hs.id_le N).trans (hsle N)
  have hG := hN _ hindex
  rw [dist_zero_right] at hG
  have hdist := eval_dist (a (j (st N))) G (st (N + 1)).2
    isClosed_closure.measurableSet (hglue (N + 1))
    (fun x => (hg (Nat.find (hcover x))).2 x) (hg (N + 1)).2
  have htail' : (a (j (st N))).totalVariation.real (closure (V (st (N+1)).1))ᶜ <
      ε / 8 := (measureReal_mono (compl_subset_compl.mpr subset_closure)).trans_lt (htail (st N))
  have he : evaluate (a (j (st N))) (st (N + 1)).2 =
      evaluate (a (j (st N))) (st N).2 + evaluate (a (j (st N))) (f (st N)) :=
    eval_add_fun _ _ _
  rw [Real.norm_eq_abs] at hG hdist
  have hprev : - (ε / 8) < evaluate (a (j (st N))) (st N).2 := by
    have hh := hsmall (st N)
    rw [Real.norm_eq_abs] at hh
    exact (abs_lt.mp hh).1
  linarith [(abs_lt.mp hG).2, (abs_le.mp hdist).1, hbig (st N)]

private theorem step_cover (S : Set (SignedMeasure X))
    (h : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
      ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : BC X, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f)))
    {V : ℕ → Set X} (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : ⋃ n, V n = univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ ν ∈ S, ν.totalVariation.real (closure (V N))ᶜ ≤ δ := by
  by_contra! H
  choose a ha hbig using H
  obtain ⟨μ, φ, hφ, hlim⟩ := h a ha
  have ht : Tendsto (fun n => μ.totalVariation.real (V (φ n))ᶜ) atTop (𝓝 0) :=
    (tail_real μ.totalVariation ho hm hu).comp hφ.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (δ / 2) (by positivity))
  let V' (n : ℕ) := V (φ (n + N₀))
  have ho' : ∀ n, IsOpen (V' n) := fun n => ho _
  have hm' : Monotone V' := fun i j hij => hm (hφ.monotone (Nat.add_le_add_right hij N₀))
  have hu' : ⋃ n, V' n = univ := by
    apply eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hu.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨k, hm ((Nat.le_add_right k N₀).trans (hφ.id_le (k + N₀))) hk⟩
  let b (n : ℕ) := a (φ (n + N₀)) - μ
  have hb : ∀ f : BC X, Tendsto (fun n => evaluate (b n) f) atTop (𝓝 0) := by
    intro f
    simp only [b, eval_sub_measure]
    have h1 := (hlim f).comp (tendsto_add_atTop_nat N₀)
    simpa only [Function.comp_apply, sub_self] using h1.sub_const (evaluate μ f)
  obtain ⟨n, hn⟩ := no_escape ho' hm' hu' b hb (δ / 2) (by positivity)
  have h1 : δ < (a (φ (n + N₀))).totalVariation.real (closure (V' n))ᶜ := hbig (φ (n + N₀))
  have h2 : μ.totalVariation.real (closure (V' n))ᶜ < δ / 2 :=
    (measureReal_mono (compl_subset_compl.mpr subset_closure)).trans_lt
      (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have h3 := totalVariation_real_sub_ge μ (a (φ (n + N₀))) (closure (V' n))ᶜ
  linarith

private theorem tight_of_seq_compact (S : Set (SignedMeasure X))
    (h : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
      ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
        ∀ f : BC X, Tendsto (fun n => evaluate (a (φ n)) f) atTop (𝓝 (evaluate μ f))) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε := by
  intro ε hε
  rcases isEmpty_or_nonempty X with hempty | hnonempty
  · refine ⟨∅, isCompact_empty, fun μ _ => ?_⟩
    rw [Set.eq_empty_of_isEmpty ∅ᶜ, measure_empty]
    exact _root_.zero_le
  obtain ⟨r, hrpos, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq X
  let V (m n : ℕ) : Set X := ⋃ i ≤ n, Metric.ball (x i) (1 / ((m : ℝ) + 1))
  have ho (m n : ℕ) : IsOpen (V m n) := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hm (m : ℕ) : Monotone (V m) :=
    fun i j hij => biUnion_subset_biUnion_left fun k hk => le_trans hk hij
  have hu (m : ℕ) : ⋃ n, V m n = univ := by
    apply eq_univ_iff_forall.mpr fun y => ?_
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hx y (1 / ((m : ℝ) + 1)) (by positivity)
    exact mem_iUnion.mpr ⟨i, mem_biUnion (le_refl i) (Metric.mem_ball.mpr hi)⟩
  choose N hN using fun m : ℕ =>
    step_cover S h (ho m) (hm m) (hu m) (δ := r / 2 ^ (m + 1)) (by positivity)
  let K : Set X := ⋂ m : ℕ, closure (V m (N m))
  have hclosed : IsClosed K := isClosed_iInter fun _ => isClosed_closure
  have htb : TotallyBounded K := by
    refine Metric.totallyBounded_iff.mpr fun δ hδ => ?_
    obtain ⟨m, hmδ⟩ := exists_nat_one_div_lt hδ
    refine ⟨x '' Iic (N m), (finite_Iic (N m)).image x, ?_⟩
    intro z hz
    have hz' : z ∈ closure (V m (N m)) := mem_iInter.mp hz m
    have hsub : V m (N m) ⊆ ⋃ i ≤ N m, Metric.closedBall (x i) (1 / ((m : ℝ) + 1)) :=
      iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
    have hc : IsClosed (⋃ i ≤ N m, Metric.closedBall (x i) (1 / ((m : ℝ) + 1))) :=
      (finite_Iic (N m)).isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (closure_minimal hsub hc hz')
    exact mem_iUnion₂.mpr ⟨x i, mem_image_of_mem x hi,
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hzi).trans_lt hmδ)⟩
  refine ⟨K, isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hclosed.isComplete⟩, fun μ hμ => ?_⟩
  have hcompl : Kᶜ = ⋃ m : ℕ, (closure (V m (N m)))ᶜ := compl_iInter _
  rw [hcompl]
  calc
    μ.totalVariation (⋃ m : ℕ, (closure (V m (N m)))ᶜ)
      ≤ ∑' m : ℕ, μ.totalVariation (closure (V m (N m)))ᶜ := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (r / 2 ^ (m + 1)) := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ.totalVariation _)]
      exact ENNReal.ofReal_le_ofReal (hN m μ hμ)
    _ = ENNReal.ofReal r := by
      have heq : (fun m : ℕ => r / 2 ^ (m + 1)) = fun m : ℕ => (r / 2) * (1 / 2 : ℝ) ^ m := by
        ext m; rw [pow_succ, one_div, inv_pow]; ring
      have hsum : Summable (fun m : ℕ => r / 2 ^ (m + 1)) := by
        rw [heq]
        exact summable_geometric_two.mul_left (r / 2)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum, heq,
        tsum_mul_left, tsum_geometric_two]
      congr 1
      ring
    _ ≤ ε := hrle

end OMA.ProkhorovAux

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  intro X _ _ _ _ _ S
  constructor
  · intro h
    exact ⟨OMA.ProkhorovAux.mass_bound S h, OMA.ProkhorovAux.tight_of_seq_compact S h⟩
  · rintro ⟨⟨M, hM, hm⟩, ht⟩ a ha
    exact OMA.ProkhorovAux.signed_subseq a M hM (fun n => hm _ (ha n))
      (fun ε hε => let ⟨K, hK, hK'⟩ := ht ε hε; ⟨K, hK, fun n => hK' _ (ha n)⟩)
