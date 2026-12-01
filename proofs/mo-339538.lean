import OMAStatements.S_mo_339538

noncomputable section

namespace MO339538

open OMA.S_mo_339538 MeasureTheory Set
open MeasureTheory.Measure hiding conv map_sum
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

private lemma integrable_continuous {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] {f : X → E} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma continuous_leftC (f : C(G, ℂ)) : Continuous (fun g : G => leftC g f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    f.continuous.comp (continuous_fst.inv.mul continuous_snd)

private def leftKernel (h : C(G, ℂ)) (x : G) : C(G, ℂ) :=
  ⟨fun z => star (h (x * z⁻¹)), (h.continuous.comp (continuous_const.mul continuous_inv)).star⟩

private lemma continuous_leftKernel (h : C(G, ℂ)) : Continuous (leftKernel h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (h.continuous.comp (continuous_fst.mul continuous_snd.inv)).star

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

private lemma translate_one (u : H μ) : translate μ 1 u = u := by
  change (DomMulAct.mk (1 : G)⁻¹) • u = u
  simp

private lemma translate_mul (g k : G) (u : H μ) :
    translate μ (g * k) u = translate μ g (translate μ k u) := by
  change (DomMulAct.mk (g * k)⁻¹) • u =
    (DomMulAct.mk g⁻¹) • ((DomMulAct.mk k⁻¹) • u)
  rw [mul_inv_rev, DomMulAct.mk_mul, mul_smul]

private lemma inner_translate (g : G) (u w : H μ) :
    ⟪translate μ g u, w⟫_ℂ = ⟪u, translate μ g⁻¹ w⟫_ℂ := by
  rw [← (translate μ g).inner_map_map u (translate μ g⁻¹ w),
    ← translate_mul, mul_inv_cancel, translate_one]

private lemma translate_mem_cyclic (v : H μ) (g : G) (u : H μ) (hu : u ∈ cyclic μ v) :
    translate μ g u ∈ cyclic μ v := by
  change u ∈ Submodule.span ℂ (range fun k : G => translate μ k v) at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    exact Submodule.subset_span ⟨g * k, translate_mul μ g k v⟩
  | zero => simp
  | add u w _ _ hu hw => simpa only [map_add] using (cyclic μ v).add_mem hu hw
  | smul a u _ hu => simpa only [map_smul] using (cyclic μ v).smul_mem a hu

variable [CompactSpace G]

private lemma continuous_translate (u : H μ) : Continuous (fun g : G => translate μ g u) := by
  let a (g : G) : C(G, G) := ⟨fun x => g⁻¹ * x, continuous_const.mul continuous_id⟩
  have ha : Continuous a :=
    ContinuousMap.continuous_of_continuous_uncurry a (continuous_fst.inv.mul continuous_snd)
  exact (continuous_const (y := u)).compMeasurePreservingLp ha
    (fun g => measurePreserving_mul_left μ g⁻¹) (by simp)

private lemma conv_apply (h f : C(G, ℂ)) (x : G) :
    conv μ h f x = ∫ y, h y * f (y⁻¹ * x) ∂μ :=
  ContinuousMap.integral_apply
    (integrable_continuous μ (h.continuous.smul (continuous_leftC f))) x

variable [IsProbabilityMeasure μ]

private abbrev toL2 : C(G, ℂ) →L[ℂ] H μ := ContinuousMap.toLp 2 μ ℂ

private lemma translate_toLp (g : G) (h : C(G, ℂ)) :
    translate μ g (toL2 μ h) = toL2 μ (leftC g h) := by
  let hp := measurePreserving_mul_left μ g⁻¹
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (toL2 μ h) hp).trans
    (((ContinuousMap.coeFn_toLp μ h).comp_tendsto hp.quasiMeasurePreserving.tendsto_ae).trans
      (ContinuousMap.coeFn_toLp μ (leftC g h)).symm)

private lemma toLp_conv (h f : C(G, ℂ)) :
    toL2 μ (conv μ h f) = ∫ y, h y • translate μ y (toL2 μ f) ∂μ := by
  have hi : Integrable (fun y => h y • leftC y f) μ :=
    integrable_continuous μ (h.continuous.smul (continuous_leftC f))
  rw [conv, ← (toL2 μ).integral_comp_comm hi]
  simp only [map_smul, translate_toLp]

private lemma eq_of_leftInvariant (ν : Measure G) [IsMulLeftInvariant ν]
    [IsProbabilityMeasure ν] : ν = μ := by
  let : IsHaarMeasure ν := isHaarMeasure_of_isCompact_nonempty_interior ν univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact isHaarMeasure_eq_of_isProbabilityMeasure ν μ

private lemma invInvariant : IsInvInvariant μ := by
  let : IsMulRightInvariant μ := ⟨fun g => by
    let : IsProbabilityMeasure (Measure.map (· * g) μ) :=
      isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact eq_of_leftInvariant μ _⟩
  let : IsProbabilityMeasure μ.inv := isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨eq_of_leftInvariant μ μ.inv⟩

private def leftConvolution (h : C(G, ℂ)) : H μ →L[ℂ] H μ :=
  let L : H μ →ₗ[ℂ] H μ :=
    { toFun := fun u => ∫ y, h y • translate μ y u ∂μ
      map_add' := fun u w => by
        simp only [map_add, smul_add]
        exact integral_add
          (integrable_continuous μ (h.continuous.smul (continuous_translate μ u)))
          (integrable_continuous μ (h.continuous.smul (continuous_translate μ w)))
      map_smul' := fun c u => by
        simp only [map_smul, RingHom.id_apply, smul_comm (h _) c, integral_smul] }
  L.mkContinuous ‖h‖ fun u => by
    have hbound : ∀ᵐ y ∂μ, ‖h y • translate μ y u‖ ≤ ‖h‖ * ‖u‖ :=
      ae_of_all _ fun y => by
        rw [norm_smul, (translate μ y).norm_map]
        exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm y) (norm_nonneg u)
    change ‖∫ y, h y • translate μ y u ∂μ‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const hbound

private lemma leftConvolution_apply (h : C(G, ℂ)) (u : H μ) :
    leftConvolution μ h u = ∫ y, h y • translate μ y u ∂μ := rfl

/-- Convolution with a continuous left factor gives a continuous representative. -/
private def smoothCLM (h : C(G, ℂ)) : H μ →L[ℂ] C(G, ℂ) :=
  let smooth (u : H μ) : C(G, ℂ) :=
    ⟨fun x => ⟪toL2 μ (leftKernel h x), u⟫_ℂ,
      ((toL2 μ).continuous.comp (continuous_leftKernel h)).inner continuous_const⟩
  let L : H μ →ₗ[ℂ] C(G, ℂ) :=
    { toFun := smooth
      map_add' := fun u w => by
        ext x
        exact inner_add_right _ u w
      map_smul' := fun c u => by
        ext x
        exact inner_smul_right _ u c }
  L.mkContinuous (‖toL2 μ‖ * ‖h‖) fun u => by
    apply (ContinuousMap.norm_le (L u) (mul_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).2
    intro x
    have hk : ‖leftKernel h x‖ ≤ ‖h‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
      intro z
      simpa [leftKernel] using h.norm_coe_le_norm (x * z⁻¹)
    change ‖⟪toL2 μ (leftKernel h x), u⟫_ℂ‖ ≤ _
    calc
      _ ≤ ‖toL2 μ (leftKernel h x)‖ * ‖u‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ (‖toL2 μ‖ * ‖h‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (((toL2 μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))) (norm_nonneg _)

private lemma smooth_toLp (h f : C(G, ℂ)) : smoothCLM μ h (toL2 μ f) = conv μ h f := by
  let _ := invInvariant μ
  ext x
  change ⟪toL2 μ (leftKernel h x), toL2 μ f⟫_ℂ = conv μ h f x
  rw [ContinuousMap.inner_toLp, conv_apply]
  have hchange := integral_div_left_eq_self (fun y => h y * f (y⁻¹ * x)) μ x
  refine Eq.trans ?_ hchange
  congr 1
  funext z
  simp [leftKernel, div_eq_mul_inv, mul_comm]

private lemma inner_leftConvolution (h : C(G, ℂ)) (u w : H μ) :
    ⟪w, leftConvolution μ h u⟫_ℂ = ∫ y, h y * ⟪w, translate μ y u⟫_ℂ ∂μ := by
  have hi : Integrable (fun y => h y • translate μ y u) μ :=
    integrable_continuous μ (h.continuous.smul (continuous_translate μ u))
  rw [leftConvolution_apply]
  refine ((innerSL ℂ w).integral_comp_comm hi).symm.trans
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  change ⟪w, h y • translate μ y u⟫_ℂ = _
  exact inner_smul_right w (translate μ y u) (h y)

private lemma leftConvolution_mem {V : Submodule ℂ (H μ)} [FiniteDimensional ℂ V]
    (hV : ∀ g u, u ∈ V → translate μ g u ∈ V) (h : C(G, ℂ)) {u : H μ} (hu : u ∈ V) :
    leftConvolution μ h u ∈ V := by
  rw [leftConvolution_apply]
  exact (V.restrictScalars ℝ).convex.integral_mem V.closed_of_finiteDimensional
    (ae_of_all _ fun g => V.smul_mem _ (hV g u hu))
    (integrable_continuous μ (h.continuous.smul (continuous_translate μ u)))

private lemma conv_inner {f : C(G, ℂ)} (hf : ∀ x, f x = star (f x⁻¹))
    (h : C(G, ℂ)) (x : G) :
    conv μ h f x = ⟪translate μ x (toL2 μ f), toL2 μ h⟫_ℂ := by
  rw [translate_toLp, ContinuousMap.inner_toLp, conv_apply]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  change h y * f (y⁻¹ * x) = h y * star (f (x⁻¹ * y))
  rw [hf (y⁻¹ * x), mul_inv_rev, inv_inv]

private lemma conv_idem_range {f : C(G, ℂ)} (hf : ∀ x, f x = star (f x⁻¹))
    (hidem : conv μ f f = f) (h : C(G, ℂ)) :
    conv μ (conv μ h f) f = conv μ h f := by
  ext x
  rw [conv_inner μ hf, toLp_conv, ← leftConvolution_apply, inner_leftConvolution, conv_apply]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  congr 1
  rw [← (translate μ y⁻¹).inner_map_map, ← translate_mul, ← translate_mul, inv_mul_cancel,
    translate_one, ← conv_inner μ hf, hidem]

variable [T2Space G]

private lemma smooth_eq_leftConvolution (h : C(G, ℂ)) (u : H μ) :
    toL2 μ (smoothCLM μ h u) = leftConvolution μ h u := by
  have hd := ContinuousMap.toLp_denseRange ℂ μ (p := 2) ℂ (by simp)
  apply congrFun (hd.equalizer ((toL2 μ).continuous.comp (smoothCLM μ h).continuous)
    (leftConvolution μ h).continuous ?_) u
  funext f
  simp only [Function.comp_apply, smooth_toLp, toLp_conv, leftConvolution_apply]

/-- The continuous members of an invariant finite-dimensional subspace exhaust the subspace. -/
private lemma continuous_rep (V : Submodule ℂ (H μ)) [FiniteDimensional ℂ V]
    (hV : ∀ g u, u ∈ V → translate μ g u ∈ V) (w : H μ) (hw : w ∈ V) :
    ∃ k : C(G, ℂ), toL2 μ k = w := by
  let W := V ⊓ LinearMap.range (toL2 μ).toLinearMap
  let _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (inf_le_left : W ≤ V)
  let u := w - W.starProjection w
  have huV : u ∈ V := V.sub_mem hw (W.starProjection_apply_mem w).1
  have huW : u ∈ Wᗮ := W.sub_starProjection_mem_orthogonal w
  let c (g : G) : ℂ := ⟪u, translate μ g u⟫_ℂ
  have hc : Continuous c := continuous_const.inner (continuous_translate μ u)
  let h : C(G, ℂ) := ⟨fun g => star (c g), hc.star⟩
  have hm : leftConvolution μ h u ∈ W :=
    ⟨leftConvolution_mem μ hV h huV, ⟨smoothCLM μ h u, smooth_eq_leftConvolution μ h u⟩⟩
  have hz : (∫ g, star (c g) * c g ∂μ) = 0 := by
    exact (inner_leftConvolution μ h u u).symm.trans ((W.mem_orthogonal' u).1 huW _ hm)
  have hc2 : Continuous (fun g => ‖c g‖ ^ 2) := hc.norm.pow 2
  have hz' : (∫ g, ‖c g‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans hz
    change ((‖c g‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (c g) * c g
    simpa only [Complex.ofReal_pow] using (Complex.conj_mul' (c g)).symm
  have hc1 : ‖c 1‖ ^ 2 = 0 := by
    by_contra hn
    have hp := hc2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) hn
    exact hp.ne' hz'
  have hu0 : u = 0 := by
    have h1 : c 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc1)
    exact inner_self_eq_zero.mp (by simpa only [c, translate_one] using h1)
  have heq : w = W.starProjection w := sub_eq_zero.mp hu0
  exact heq.symm ▸ (W.starProjection_apply_mem w).2

/-- The kernel is the vector representing evaluation at the identity on the invariant subspace. -/
private theorem kernel_exists (V : Submodule ℂ (H μ)) [FiniteDimensional ℂ V]
    (hV : ∀ g u, u ∈ V → translate μ g u ∈ V) :
    ∃ f : C(G, ℂ), kernelFor μ V f ∧ (∀ h : C(G, ℂ), kernelFor μ V h → h = f) ∧
      (Module.finrank ℂ V : ℝ) = ‖toL2 μ f‖ ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℂ V
  choose e he using fun i => continuous_rep μ V hV (b i : H μ) (b i).property
  have heV (i : Fin (Module.finrank ℂ V)) : toL2 μ (e i) ∈ V := he i ▸ (b i).property
  have expand (w : C(G, ℂ)) (hw : toL2 μ w ∈ V) :
      ∑ i, ⟪toL2 μ (e i), toL2 μ w⟫_ℂ • e i = w := by
    apply ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)
    simpa only [map_sum, map_smul, he, Submodule.coe_sum, Submodule.coe_smul,
      Submodule.coe_inner] using
      congrArg (fun z : V => (z : H μ)) (b.sum_repr' ⟨toL2 μ w, hw⟩)
  let f : C(G, ℂ) := ∑ i, star (e i 1) • e i
  have hfV : toL2 μ f ∈ V := by
    simp only [f, map_sum, map_smul]
    exact V.sum_mem fun i _ => V.smul_mem _ (heV i)
  have reproduce (w : C(G, ℂ)) (hw : toL2 μ w ∈ V) : ⟪toL2 μ f, toL2 μ w⟫_ℂ = w 1 := by
    calc
      ⟪toL2 μ f, toL2 μ w⟫_ℂ = ∑ i, ⟪toL2 μ (e i), toL2 μ w⟫_ℂ * e i 1 := by
        simp only [f, map_sum, map_smul, sum_inner, inner_smul_left]
        apply Finset.sum_congr rfl
        intro i _
        change star (star (e i 1)) * _ = _
        rw [star_star, mul_comm]
      _ = w 1 := by
        simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using
          congrArg (fun k : C(G, ℂ) => k 1) (expand w hw)
  have translated_reproduce (x : G) (w : C(G, ℂ)) (hw : toL2 μ w ∈ V) :
      ⟪translate μ x (toL2 μ f), toL2 μ w⟫_ℂ = w x := by
    rw [inner_translate, translate_toLp, reproduce _]
    · simp [leftC]
    · rw [← translate_toLp]
      exact hV x⁻¹ _ hw
  have hmatrix (x : G) : ⟪translate μ x (toL2 μ f), toL2 μ f⟫_ℂ = f x :=
    translated_reproduce x f hfV
  have hfstar (x : G) : f x = star (f x⁻¹) := by
    rw [← hmatrix x, ← hmatrix x⁻¹, inner_translate μ x]
    exact (inner_conj_symm _ _).symm
  have project (h : C(G, ℂ)) : toL2 μ (conv μ h f) = V.starProjection (toL2 μ h) := by
    obtain ⟨k, hk⟩ := continuous_rep μ V hV _ (V.starProjection_apply_mem (toL2 μ h))
    have hkV : toL2 μ k ∈ V := hk ▸ V.starProjection_apply_mem (toL2 μ h)
    suffices conv μ h f = k by rw [this, hk]
    ext x
    let u : V := ⟨translate μ x (toL2 μ f), hV x _ hfV⟩
    calc
      conv μ h f x = ⟪translate μ x (toL2 μ f), toL2 μ h⟫_ℂ := conv_inner μ hfstar h x
      _ = ⟪translate μ x (toL2 μ f), V.starProjection (toL2 μ h)⟫_ℂ :=
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u (toL2 μ h)).symm
      _ = k x := hk ▸ translated_reproduce x k hkV
  have hinj := ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ) (E := ℂ)
  have hfix (w : C(G, ℂ)) (hw : toL2 μ w ∈ V) : conv μ w f = w := by
    apply hinj
    rw [project, Submodule.starProjection_eq_self_iff.mpr hw]
  refine ⟨f, ⟨hfix f hfV, hfstar, ?_⟩, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨k, rfl⟩ := continuous_rep μ V hV w hw
      exact ⟨k, congrArg (fun h => toL2 μ h) (hfix k hw)⟩
    · rintro ⟨k, rfl⟩
      rw [project]
      exact V.starProjection_apply_mem (toL2 μ k)
  · intro h hh
    obtain ⟨hhidem, hhstar, hhrange⟩ := hh
    have hhV : toL2 μ h ∈ V := (hhrange _).2 ⟨h, by rw [hhidem]⟩
    have hhreproduce (w : C(G, ℂ)) (hw : toL2 μ w ∈ V) : ⟪toL2 μ h, toL2 μ w⟫_ℂ = w 1 := by
      obtain ⟨k, hk⟩ := (hhrange _).1 hw
      have hwk := hinj hk
      have hconv : conv μ w h = w := by
        rw [← hwk, conv_idem_range μ hhstar hhidem]
      calc
        ⟪toL2 μ h, toL2 μ w⟫_ℂ = conv μ w h 1 := by rw [conv_inner μ hhstar, translate_one]
        _ = w 1 := by rw [hconv]
    have hzero : ⟪toL2 μ (h - f), toL2 μ (h - f)⟫_ℂ = 0 := by
      have hsub : toL2 μ (h - f) ∈ V := by
        rw [map_sub]
        exact V.sub_mem hhV hfV
      calc
        _ = ⟪toL2 μ h, toL2 μ (h - f)⟫_ℂ -
            ⟪toL2 μ f, toL2 μ (h - f)⟫_ℂ := by rw [← inner_sub_left, map_sub]
        _ = 0 := by rw [hhreproduce _ hsub, reproduce _ hsub, sub_self]
    apply hinj
    exact sub_eq_zero.mp (by simpa only [map_sub] using inner_self_eq_zero.mp hzero)
  · have hdiag (x : G) : (∑ i, e i x * star (e i x)) = f 1 := by
      have hw : toL2 μ (leftC x f) ∈ V := by
        rw [← translate_toLp]
        exact hV x _ hfV
      have hcoef (i : Fin (Module.finrank ℂ V)) :
          ⟪toL2 μ (e i), toL2 μ (leftC x f)⟫_ℂ = star (e i x) := by
        rw [← translate_toLp, ← translated_reproduce x (e i) (heV i)]
        exact (inner_conj_symm _ _).symm
      have h := congrArg (fun k : C(G, ℂ) => k x) (expand (leftC x f) hw)
      calc
        _ = ∑ i, star (e i x) * e i x := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = leftC x f x := by
          simpa only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, hcoef]
            using h
        _ = f 1 := by simp [leftC]
    have htrace : f 1 = (Module.finrank ℂ V : ℂ) := by
      calc
        f 1 = ∫ _ : G, f 1 ∂μ := by simp
        _ = ∫ x, ∑ i, e i x * star (e i x) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x => (hdiag x).symm)
        _ = ∑ i, ∫ x, e i x * star (e i x) ∂μ :=
          integral_finsetSum _ fun i _ =>
            integrable_continuous μ ((e i).continuous.mul (e i).continuous.star)
        _ = (Module.finrank ℂ V : ℂ) := by
          have hi (i : Fin (Module.finrank ℂ V)) :
              (∫ x, e i x * star (e i x) ∂μ) = 1 := by
            calc
              _ = ⟪toL2 μ (e i), toL2 μ (e i)⟫_ℂ :=
                (ContinuousMap.inner_toLp μ (e i) (e i)).symm
              _ = 1 := by
                rw [he, ← Submodule.coe_inner V (b i) (b i), b.inner_eq_ite, if_pos rfl]
          calc
            _ = ∑ _i : Fin (Module.finrank ℂ V), (1 : ℂ) :=
              Finset.sum_congr rfl fun i _ => hi i
            _ = _ := by simp
    calc
      (Module.finrank ℂ V : ℝ) = (f 1).re := by rw [htrace]; simp
      _ = (⟪toL2 μ f, toL2 μ f⟫_ℂ).re := congrArg Complex.re (reproduce f hfV).symm
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) _

end MO339538

theorem OMA.solution : type_of% @OMA.S_mo_339538.main := by
  intro G _ _ _ _ _ _ _ μ _ _ v _
  exact MO339538.kernel_exists μ _ (MO339538.translate_mem_cyclic μ v)
