import OMAStatements.S_mo_406806
open OMA.S_mo_406806
open MeasureTheory Set Function Bundle Manifold
open scoped ContDiff ENNReal Bundle InnerProductSpace Topology Manifold

namespace OMAModes

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma exp_deriv (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t := by
  simpa using ((hasDerivAt_id t).ofReal_comp.const_mul a).cexp

lemma derivative_iff (R : ℝ → E →ₗᵢ[ℂ] E)
    (hzero : ∀ u, R 0 u = u)
    (hadd : ∀ s t u, R (s + t) u = R s (R t u))
    (a : ℂ) (u : E) :
    HasDerivAt (fun t => R t u) (a • u) 0 ↔
      ∀ t : ℝ, R t u = Complex.exp (a * (t : ℂ)) • u := by
  constructor
  · intro h
    have H (t : ℝ) : HasDerivAt (fun s => R s u) (a • R t u) t := by
      let L := (R t).toContinuousLinearMap.restrictScalars ℝ
      have h₁ := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      have ht : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have h₁' : HasDerivAt (L ∘ fun s => R s u) (L (a • u)) ((fun s : ℝ => s - t) t) := by
        simpa only [sub_self] using h₁
      have h₂ := h₁'.scomp (h := fun s : ℝ => s - t) t ht
      simp only [one_smul] at h₂
      change HasDerivAt (fun s : ℝ => R t (R (s - t) u)) (R t (a • u)) t at h₂
      rw [map_smul] at h₂
      refine h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      change R s u = R t (R (s - t) u)
      rw [← hadd, show t + (s - t) = s by ring]
    let f := fun t : ℝ => Complex.exp ((-a) * (t : ℂ)) • R t u
    have hf (t : ℝ) : HasDerivAt f 0 t := by
      have hd := (exp_deriv (-a) t).smul (H t)
      rwa [smul_smul, mul_neg, neg_smul, add_neg_cancel] at hd
    intro t
    have he := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t 0
    have he' : Complex.exp ((-a) * (t : ℂ)) • R t u = u := by
      simpa [f, hzero] using he
    calc
      R t u = Complex.exp (a * (t : ℂ)) •
          (Complex.exp ((-a) * (t : ℂ)) • R t u) := by
        rw [smul_smul, ← Complex.exp_add]
        simp
      _ = _ := by rw [he']
  · intro h
    have hd := (exp_deriv a 0).smul_const u
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall h)

noncomputable def eigens (R : ℝ → E →ₗᵢ[ℂ] E) (k : ℤ) : Submodule ℂ E where
  carrier := {u | ∀ t : ℝ, R t u = Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) • u}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    simpa only [map_add, smul_add] using congrArg₂ (· + ·) (hx t) (hy t)
  smul_mem' := by
    intro c x hx t
    simp only [map_smul, hx t, smul_comm c]

lemma eigens_closed (R : ℝ → E →ₗᵢ[ℂ] E) (k : ℤ) :
    IsClosed (eigens R k : Set E) := by
  change IsClosed {u | ∀ t : ℝ, R t u = Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) • u}
  rw [← iInter_ofPred]
  exact isClosed_iInter fun t => isClosed_eq (R t).continuous (continuous_const.smul continuous_id)

lemma eigens_orth (R : ℝ → E →ₗᵢ[ℂ] E) {j k : ℤ} (hjk : j ≠ k)
    {u v : E} (hu : u ∈ eigens R j) (hv : v ∈ eigens R k) : inner ℂ u v = 0 := by
  by_contra hn
  have h (t : ℝ) :
      Complex.exp ((Complex.I * (j : ℂ)) * (t : ℂ)) =
        Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) := by
    let a := Complex.exp ((Complex.I * (j : ℂ)) * (t : ℂ))
    let b := Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ))
    have hj : R t u = a • u := hu t
    have hk : R t v = b • v := hv t
    have e₁ : inner ℂ (R t u) (R t v) = inner ℂ u v := (R t).inner_map_map u v
    have e₂ : inner ℂ (R t u) (a • v) = inner ℂ u v := by
      have ha : ‖a‖ = 1 := by simp [a, Complex.norm_exp, Complex.mul_re]
      rw [hj, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, ha]
      norm_num
    have hc : starRingEnd ℂ a * inner ℂ u v ≠ 0 :=
      mul_ne_zero (by simp [a, Complex.exp_ne_zero]) hn
    apply mul_right_cancel₀ hc
    simpa only [hk, hj, inner_smul_right, inner_smul_left] using e₂.trans e₁.symm
  have h₁ := exp_deriv (Complex.I * (j : ℂ)) 0
  have h₂ := exp_deriv (Complex.I * (k : ℂ)) 0
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall h))
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at he
  exact hjk (Int.cast_injective (mul_left_cancel₀ Complex.I_ne_zero he))

end Abstract

section Sum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma expansion (R : ℝ → E →ₗᵢ[ℂ] E)
    (htotal : ∀ u : E, (∀ k : ℤ, ∀ v ∈ eigens R k, inner ℂ v u = 0) → u = 0)
    (u : E) :
    ∃ modes : ℤ → E, (∀ k, modes k ∈ eigens R k) ∧ HasSum modes u := by
  classical
  let G := fun k : ℤ => eigens R k
  let V : (k : ℤ) → G k →ₗᵢ[ℂ] E := fun k => (G k).subtypeₗᵢ
  letI (k : ℤ) : CompleteSpace (G k) := (eigens_closed R k).isComplete.completeSpace_coe
  have hV : OrthogonalFamily ℂ (fun k => ↥(G k)) V := by
    intro j k hjk x y
    exact eigens_orth R hjk x.property y.property
  let L := hV.linearIsometry
  have hsingle (k : ℤ) (x : G k) : L (lp.single 2 k x) = V k x := by
    rw [OrthogonalFamily.linearIsometry_apply, tsum_eq_single k]
    · simp
    · intro i hi
      rw [lp.single_apply_ne (E := fun i => ↥(G i)) 2 k x hi, map_zero]
  let K := L.toLinearMap.range
  have hK : IsComplete (K : Set E) := by
    change IsComplete (range L)
    exact L.isometry.isUniformInducing.isComplete_range
  letI : CompleteSpace K := hK.completeSpace_coe
  have horth : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply htotal x
    intro k v hv
    apply (Submodule.mem_orthogonal K x).mp hx v
    exact ⟨lp.single 2 k ⟨v, hv⟩, hsingle k ⟨v, hv⟩⟩
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  have hu : u ∈ K := htop ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ := hu
  refine ⟨fun k => V k (w k), fun k => (w k).property, ?_⟩
  change L w = u at hw
  have hs := L.toContinuousLinearMap.hasSum (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) w)
  change HasSum (fun k => L (lp.single 2 k (w k))) (L w) at hs
  simpa only [hsingle, hw] using hs

end Sum

section Product

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

lemma char_norm (k : ℤ) (y : Angle) : ‖fourier k y‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

lemma char_shift (k : ℤ) (r : ℝ) (y : Angle) :
    fourier k ((r : Angle) + y) =
      Complex.exp ((Complex.I * (k : ℂ)) * (r : ℂ)) * fourier k y := by
  have hr : fourier k (r : Angle) = Complex.exp ((Complex.I * (k : ℂ)) * (r : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    change 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = _
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [← hr]
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

noncomputable def testFun (k : ℤ) (s : Set X) (p : X × Angle) : ℂ :=
  (s ×ˢ (univ : Set Angle)).indicator (fun q => fourier k q.2) p

lemma test_memLp (k : ℤ) {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ⊤) :
    MemLp (testFun k s) 2 (μ.prod arcMeasure) := by
  change MemLp ((s ×ˢ (univ : Set Angle)).indicator (fun q : X × Angle => fourier k q.2)) 2 _
  rw [memLp_indicator_iff_restrict (hs.prod MeasurableSet.univ)]
  letI : IsFiniteMeasure ((μ.prod arcMeasure).restrict (s ×ˢ (univ : Set Angle))) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top hfin (measure_lt_top _ _)⟩
  apply MemLp.of_bound ((fourier k).continuous.measurable.comp measurable_snd).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun p => (char_norm k p.2).le

lemma angularMP (t : Angle) :
    MeasurePreserving (rotateAngle (M := X) t) (μ.prod arcMeasure) (μ.prod arcMeasure) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_left arcMeasure t)

noncomputable def angular (r : ℝ) : Lp ℂ 2 (μ.prod arcMeasure) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod arcMeasure) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (angularMP μ (r : Angle))

lemma test_eigen (k : ℤ) {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ⊤) :
    (test_memLp μ k hs hfin).toLp (testFun k s) ∈ eigens (angular μ) k := by
  intro r
  let h := test_memLp μ k hs hfin
  let v := h.toLp (testFun k s)
  let a := Complex.exp ((Complex.I * (k : ℂ)) * (r : ℂ))
  apply Lp.ext
  change _ =ᵐ[μ.prod arcMeasure] ⇑(a • v)
  have h₁ := (Lp.coeFn_compMeasurePreserving v (angularMP μ (r : Angle))).trans
    ((angularMP μ (r : Angle)).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp)
  filter_upwards [h₁, Lp.coeFn_smul a v, h.coeFn_toLp] with p hp hsp hvp
  change ((Lp.compMeasurePreserving _ (angularMP μ (r : Angle))) v) p = (a • v) p
  rw [hp, hsp]
  change testFun k s (rotateAngle (r : Angle) p) = a * v p
  change v p = testFun k s p at hvp
  rw [hvp]
  by_cases hps : p.1 ∈ s
  · simpa [testFun, rotateAngle, hps, a] using char_shift k r p.2
  · simp [testFun, rotateAngle, hps]

lemma circle_total {f : Angle → ℂ} (hf : MemLp f 2 arcMeasure)
    (hz : ∀ k : ℤ, ∫ y, f y * starRingEnd ℂ (fourier k y) ∂arcMeasure = 0) :
    f =ᵐ[arcMeasure] 0 := by
  let c : ℝ≥0∞ := ENNReal.ofReal period
  have hpos : 0 < period := Fact.out
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hm : arcMeasure = c • (AddCircle.haarAddCircle : Measure Angle) :=
    AddCircle.volume_eq_smul_haarAddCircle
  have hi : (AddCircle.haarAddCircle : Measure Angle) = c⁻¹ • arcMeasure := by
    rw [hm, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]
  have hg : MemLp f 2 (AddCircle.haarAddCircle : Measure Angle) := by
    rw [hi]
    exact hf.smul_measure (by simp [hc])
  let g := hg.toLp f
  have hcoeff (k : ℤ) : fourierCoeff (⇑g) k = 0 := by
    have hz' := hz k
    rw [hm, integral_smul_measure] at hz'
    have hz'' : (∫ y : Angle, f y * starRingEnd ℂ (fourier k y) ∂AddCircle.haarAddCircle) = 0 :=
      (smul_eq_zero.mp hz').resolve_left (show c.toReal ≠ 0 by rw [ENNReal.toReal_ofReal hpos.le]; exact hpos.ne')
    rw [fourierCoeff, ← hz'']
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    change g y = f y at hy
    simp [hy, mul_comm]
  have hgz : g = 0 := (hasSum_fourier_series_L2 g).unique (by simp [hcoeff])
  have hg0 : (⇑g) =ᵐ[(AddCircle.haarAddCircle : Measure Angle)] 0 := by
    rw [hgz]
    exact Lp.coeFn_zero _ _ _
  have hf0 := hg.coeFn_toLp.symm.trans hg0
  rw [hm]
  exact Measure.smul_absolutelyContinuous.ae_le hf0

lemma product_total (u : Lp ℂ 2 (μ.prod arcMeasure))
    (horth : ∀ k : ℤ, ∀ v ∈ eigens (angular μ) k, inner ℂ v u = 0) : u = 0 := by
  let f := (Lp.aestronglyMeasurable u).mk (⇑u)
  have hfm : StronglyMeasurable f := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have huf : (⇑u) =ᵐ[μ.prod arcMeasure] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hf : MemLp f 2 (μ.prod arcMeasure) := (memLp_congr_ae huf).mp (Lp.memLp u)
  have hfib : ∀ᵐ x ∂μ, MemLp (fun y : Angle => f (x,y)) 2 arcMeasure := by
    have hi := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).prod_right_ae
    filter_upwards [hi, hf.aestronglyMeasurable.prodMk_left] with x hx hxm
    exact (memLp_two_iff_integrable_sq_norm hxm).mpr hx
  have hcoeff (k : ℤ) : ∀ᵐ x ∂μ, ∫ y : Angle, f (x,y) * starRingEnd ℂ (fourier k y) ∂arcMeasure = 0 := by
    let H := fun p : X × Angle => f p * starRingEnd ℂ (fourier k p.2)
    have hI (s : Set X) (hs : MeasurableSet s) (hfin : μ s < ⊤) :
        Integrable H ((μ.restrict s).prod arcMeasure) := by
      letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hfin⟩
      have hh := hf.restrict (s ×ˢ (univ : Set Angle))
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hh
      have hfi := hh.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      simp only [H, ← fourier_neg]
      exact hfi.mul_bdd ((fourier (-k)).continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => (char_norm (-k) p.2).le)
    apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    · intro s hs hfin
      exact (hI s hs hfin).integral_prod_left
    · intro s hs hfin
      let hv := test_memLp μ k hs hfin
      let v := hv.toLp (testFun k s)
      have hz := horth k v (test_eigen μ k hs hfin)
      rw [L2.inner_def] at hz
      have he : (∫ p : X × Angle, inner ℂ (v p) (u p) ∂μ.prod arcMeasure) =
          ∫ p : X × Angle, (s ×ˢ (univ : Set Angle)).indicator H p ∂μ.prod arcMeasure := by
        apply integral_congr_ae
        filter_upwards [hv.coeFn_toLp, huf] with p hp hp'
        rw [hp, hp', RCLike.inner_apply]
        by_cases hps : p.1 ∈ s <;> simp [H, testFun, hps]
      rw [he, integral_indicator (hs.prod MeasurableSet.univ), ← Measure.prod_restrict,
        Measure.restrict_univ, integral_prod H (hI s hs hfin)] at hz
      exact hz
  have hfzero : ∀ᵐ x ∂μ, (fun y : Angle => f (x,y)) =ᵐ[arcMeasure] 0 := by
    filter_upwards [hfib, ae_all_iff.mpr hcoeff] with x hx hcx
    exact circle_total hx hcx
  have hzero : f =ᵐ[μ.prod arcMeasure] 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hfm.measurable measurable_const)).mpr hfzero
  exact Lp.ext (huf.trans (hzero.trans (Lp.coeFn_zero _ _ _).symm))

end Product

section Composition

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {α : Measure A} {β : Measure B} {γ : Measure C}

noncomputable def compLp {f : A → B} (h : MeasurePreserving f α β) :
    Lp ℂ 2 β →ₗᵢ[ℂ] Lp ℂ 2 α :=
  Lp.compMeasurePreservingₗᵢ ℂ f h

lemma compLp_comp {f : B → C} {g : A → B}
    (hf : MeasurePreserving f β γ) (hg : MeasurePreserving g α β) (u : Lp ℂ 2 γ) :
    compLp (hf.comp hg) u = compLp hg (compLp hf u) := by
  exact DFunLike.congr_fun (Lp.compMeasurePreserving_comp hf hg) u

lemma compLp_id (u : Lp ℂ 2 α) : compLp (MeasurePreserving.id α) u = u := by
  exact DFunLike.congr_fun Lp.compMeasurePreserving_id u

lemma compLp_congr {f g : A → B} (h : f = g)
    (hf : MeasurePreserving f α β) (hg : MeasurePreserving g α β) (u : Lp ℂ 2 β) :
    compLp hf u = compLp hg u := by
  subst g
  rfl

end Composition

section Geometry

variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]
  {I : ModelWithCorners ℝ Model B} [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [MeasurableSpace M]
  (F : OrientedFrame (M := M) I) (ν : Measure M) [SigmaFinite ν]

lemma frameMP : MeasurePreserving F.param (ν.prod arcMeasure) (liouville F ν) :=
  ⟨F.param.measurable, rfl⟩

lemma rotationMP (t : Angle) :
    MeasurePreserving (rotation F t) (liouville F ν) (liouville F ν) :=
  (frameMP F ν).comp ((angularMP ν t).comp ((frameMP F ν).symm F.param))

lemma pull_zero (u : Lp ℂ 2 (liouville F ν)) :
    pullback F ν ((0 : ℝ) : Angle) u = u := by
  change compLp (rotationMP F ν ((0 : ℝ) : Angle)) u = u
  rw [compLp_congr (g := id) (by funext p; simp [OMA.S_mo_406806.rotation, rotateAngle])
    _ (MeasurePreserving.id _), compLp_id]

lemma pull_add (s t : ℝ) (u : Lp ℂ 2 (liouville F ν)) :
    pullback F ν ((s + t : ℝ) : Angle) u =
      pullback F ν (s : Angle) (pullback F ν (t : Angle) u) := by
  change compLp (rotationMP F ν ((s + t : ℝ) : Angle)) u =
    compLp (rotationMP F ν (s : Angle)) (compLp (rotationMP F ν (t : Angle)) u)
  rw [← compLp_comp]
  apply compLp_congr
  funext p
  simp [OMA.S_mo_406806.rotation, rotateAngle, AddCircle.coe_add, Function.comp_def, add_assoc, add_comm, add_left_comm]

noncomputable def transfer : Lp ℂ 2 (liouville F ν) →ₗᵢ[ℂ] Lp ℂ 2 (ν.prod arcMeasure) :=
  compLp (frameMP F ν)

noncomputable def transferBack : Lp ℂ 2 (ν.prod arcMeasure) →ₗᵢ[ℂ] Lp ℂ 2 (liouville F ν) :=
  compLp ((frameMP F ν).symm F.param)

lemma transfer_apply_back (u : Lp ℂ 2 (ν.prod arcMeasure)) :
    transfer F ν (transferBack F ν u) = u := by
  change compLp (frameMP F ν) (compLp ((frameMP F ν).symm F.param) u) = u
  rw [← compLp_comp]
  rw [compLp_congr (g := id) (by funext p; exact F.param.symm_apply_apply p)
    _ (MeasurePreserving.id _), compLp_id]

lemma transfer_commutes (t : ℝ) (u : Lp ℂ 2 (liouville F ν)) :
    transfer F ν (pullback F ν (t : Angle) u) = angular ν t (transfer F ν u) := by
  change compLp (frameMP F ν) (compLp (rotationMP F ν (t : Angle)) u) =
    compLp (angularMP ν (t : Angle)) (compLp (frameMP F ν) u)
  rw [← compLp_comp, ← compLp_comp]
  apply compLp_congr
  funext p
  simp [OMA.S_mo_406806.rotation, Function.comp_def]

lemma geom_total (u : Lp ℂ 2 (liouville F ν))
    (horth : ∀ k : ℤ, ∀ v ∈ eigens (fun t : ℝ => pullback F ν (t : Angle)) k,
      inner ℂ v u = 0) : u = 0 := by
  apply (transfer F ν).injective
  rw [map_zero]
  apply product_total ν
  intro k v hv
  let w := transferBack F ν v
  have hw : transfer F ν w = v := transfer_apply_back F ν v
  have he : w ∈ eigens (fun t : ℝ => pullback F ν (t : Angle)) k := by
    intro t
    apply (transfer F ν).injective
    rw [transfer_commutes, map_smul, hw]
    exact hv t
  rw [← hw, (transfer F ν).inner_map_map]
  exact horth k w he

end Geometry

end OMAModes

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_406806.main := by
  classical
  intro boundary M _ _ _ _ _ _ _ _ _ F ν _ harea
  let R := fun t : ℝ => pullback F ν (t : Angle)
  have he (k : ℤ) : Mode F ν k = (OMAModes.eigens R k : Set _) := by
    ext u
    exact OMAModes.derivative_iff R (OMAModes.pull_zero F ν)
      (OMAModes.pull_add F ν) (Complex.I * (k : ℂ)) u
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [he k]
    exact OMAModes.eigens_closed R k
  · intro j k hjk u hu v hv
    rw [he j] at hu
    rw [he k] at hv
    exact OMAModes.eigens_orth R hjk hu hv
  · intro u
    obtain ⟨m, hm, hs⟩ := OMAModes.expansion R (OMAModes.geom_total F ν) u
    refine ⟨m, ?_, hs⟩
    intro k
    rw [he k]
    exact hm k
