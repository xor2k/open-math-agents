import OMAStatements.S_mo_249540

open scoped Topology ContDiff InnerProduct
open Set Filter Function Metric ContinuousLinearMap

namespace OMA.Mo249540

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem gramInvertible (A : E →L[ℝ] F) (hA : Surjective A) :
    (A ∘L A†).IsInvertible := by
  have hrange : A.range = ⊤ := LinearMap.range_eq_top.mpr hA
  have hadj : Injective (A†) := LinearMap.ker_eq_bot.mp (by
    rw [← A.orthogonal_range, hrange, Submodule.top_orthogonal_eq_bot])
  have hi : Injective (A ∘L A†) := A.self_comp_adjoint_injective_iff.mpr hadj
  have hs : Surjective (A ∘L A†) := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

private theorem normal_of_localMin {f : E → F} {A : E →L[ℝ] F} {x y : E}
    (hf : HasStrictFDerivAt f A y) (hA : Surjective A)
    (hy : IsLocalMinOn (fun z => dist x z) {z | f z = f y} y) :
    ∃ a : F, (A†) a = y - x := by
  have hmin : IsLocalMinOn (fun z => ‖z - x‖ ^ 2) {z | f z = f y} y := by
    filter_upwards [hy] with z hz
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [dist_comm x, dist_eq_norm] using hz) 2
  have hd : HasStrictFDerivAt (fun z : E => ‖z - x‖ ^ 2) (2 • innerSL ℝ (y - x)) y := by
    simpa using (hasStrictFDerivAt_norm_sq (y - x)).comp y
      (hasStrictFDerivAt_sub_const (𝕜 := ℝ) (x := y) x)
  have hext : IsLocalExtrOn (fun z => ‖z - x‖ ^ 2) {z | f z = f y} y := Or.inl hmin
  obtain ⟨L, t, hne, hL⟩ := hext.exists_linear_map_of_hasStrictFDerivAt hf hd
  have ht : t ≠ 0 := by
    intro ht
    apply hne
    refine Prod.ext (LinearMap.ext fun w => ?_) ht
    obtain ⟨v, rfl⟩ := hA w
    simpa [ht] using hL v
  have horth : y - x ∈ A.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    have hv' : A v = 0 := hv
    have h := hL v
    simp [hv', innerSL_apply_apply, smul_eq_mul] at h
    simpa only [inner_sub_left] using h.resolve_left ht
  change y - x ∈ (A†).range
  rwa [← A.adjoint_toLinearMap, ← LinearMap.orthogonal_ker]

private noncomputable def normalMap (f : E → F) (q : E × F) : E × F :=
  (q.1 - ((fderiv ℝ f q.1)†) q.2, f q.1)

/-- The normal displacement and the constraint value give locally injective coordinates. -/
private theorem normalMap_injOn {f : E → F} {p : E} (hf : ContDiff ℝ 2 f)
    (hs : Surjective (fderiv ℝ f p)) :
    ∃ S ∈ 𝓝 (p, (0 : F)), InjOn (normalMap f) S := by
  let A := fderiv ℝ f p
  let B : E × F →L[ℝ] E × F :=
    (fst ℝ E F - A† ∘L snd ℝ E F).prod (A ∘L fst ℝ E F)
  have hB : Injective B := by
    apply (LinearMap.ker_eq_bot (f := B.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro q hq
    have hq' : B q = 0 := hq
    have h₁ : q.1 - (A†) q.2 = 0 := congrArg Prod.fst hq'
    have h₂ : A q.1 = 0 := congrArg Prod.snd hq'
    have h₃ : (A ∘L A†) q.2 = 0 := by
      change A ((A†) q.2) = 0
      rwa [← sub_eq_zero.mp h₁]
    have h₄ : q.2 = 0 := (gramInvertible A hs).injective (by simpa using h₃)
    exact Prod.ext (by simpa [h₄] using h₁) h₄
  have hBsurj : Surjective B := LinearMap.injective_iff_surjective.mp hB
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB)
    (LinearMap.range_eq_top.mpr hBsurj)
  have hAdj : ContDiff ℝ 1 (fun z => (fderiv ℝ f z)†) :=
    ((ContinuousLinearMap.adjoint :
      (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).contDiff).comp (hf.fderiv_right (by decide))
  have hfst : HasStrictFDerivAt (Prod.fst : E × F → E) (fst ℝ E F) (p, 0) :=
    hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (Prod.snd : E × F → F) (snd ℝ E F) (p, 0) :=
    hasStrictFDerivAt_snd
  have ha := (hAdj.hasStrictFDerivAt (by decide) (x := p)).comp (p, (0 : F)) hfst
  have hd := (hf.hasStrictFDerivAt (by decide) (x := p)).comp (p, (0 : F)) hfst
  have hcoord : HasStrictFDerivAt (normalMap f) B (p, 0) := by
    unfold normalMap
    simpa [B, A] using
      (hfst.sub (ha.clm_apply hsnd)).prodMk hd
  have he : HasStrictFDerivAt (normalMap f) (e : E × F →L[ℝ] E × F)
      (p, 0) := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective] using hcoord
  let g := he.toOpenPartialHomeomorph _
  exact ⟨g.source, g.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, g.injOn⟩

private theorem locally_unique {f : E → F} {p : E} {M V : Set E}
    (hf : ContDiff ℝ 2 f) (hV : IsOpen V) (hpV : p ∈ V) (hpM : p ∈ M)
    (hreg : ∀ y ∈ M ∩ V, Surjective (fderiv ℝ f y))
    (hM : M ∩ V = {y | f y = 0} ∩ V) :
    ∃ r > 0, ball p r ⊆ V ∧ ∀ x ∈ ball p r, ∀ y ∈ M ∩ ball p r, ∀ z ∈ M ∩ ball p r,
      IsLocalMinOn (fun w => dist x w) M y → IsLocalMinOn (fun w => dist x w) M z → y = z := by
  let A := fderiv ℝ f
  let Q := fun y => A y ∘L (A y)†
  let lift := fun q : E × E => (q.2, (Q q.2).inverse (A q.2 (q.2 - q.1)))
  obtain ⟨S, hS, hinj⟩ := normalMap_injOn hf (hreg p ⟨hpM, hpV⟩)
  have hA : ContDiff ℝ 1 A := hf.fderiv_right (by decide)
  have hAdj : ContDiff ℝ 1 (fun y => (A y)†) :=
    ((ContinuousLinearMap.adjoint :
      (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).contDiff).comp hA
  have hQ : ContDiff ℝ 1 Q := hA.clm_comp hAdj
  have hQi : (Q p).IsInvertible := gramInvertible (A p) (hreg p ⟨hpM, hpV⟩)
  have hInv : ContDiffAt ℝ 1 (fun y => (Q y).inverse) p :=
    hQi.contDiffAt_map_inverse.comp p hQ.contDiffAt
  have hinv' : ContinuousAt (fun q : E × E => (Q q.2).inverse) (p, p) :=
    ContinuousAt.comp' (g := fun y : E => (Q y).inverse) hInv.continuousAt continuousAt_snd
  have hA' : ContinuousAt (fun q : E × E => A q.2) (p, p) :=
    hA.continuous.continuousAt.comp continuousAt_snd
  have hlift : ContinuousAt lift (p, p) :=
    continuousAt_snd.prodMk (hinv'.clm_apply (hA'.clm_apply
      (continuousAt_snd.sub continuousAt_fst)))
  have hliftp : lift (p, p) = (p, 0) := by simp [lift]
  have hpre : lift ⁻¹' S ∈ 𝓝 (p, p) := hlift.preimage_mem_nhds (hliftp ▸ hS)
  rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hpre
  obtain ⟨T, hT, hTS⟩ := hpre
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hT (hV.mem_nhds hpV))
  have hrV : ball p r ⊆ V := hball.trans inter_subset_right
  refine ⟨r, hr, hrV, fun x hx y hy z hz hymin hzmin => ?_⟩
  have hcoord (w : E) (hw : w ∈ M ∩ ball p r)
      (hmin : IsLocalMinOn (fun u => dist x u) M w) :
      lift (x, w) ∈ S ∧ normalMap f (lift (x, w)) = (x, 0) := by
    have hwV := hrV hw.2
    have hwzero : f w = 0 :=
      ((hM ▸ (show w ∈ M ∩ V from ⟨hw.1, hwV⟩)) : w ∈ {y | f y = 0} ∩ V).1
    have hmin' := hmin.inter V
    rw [hM] at hmin'
    have hwN : V ∈ 𝓝[{u | f u = 0}] w :=
      mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hwV)
    have hmin'' : IsLocalMinOn (fun u => dist x u) {u | f u = f w} w := by
      rw [hwzero]
      unfold IsLocalMinOn at hmin' ⊢
      simpa only [nhdsWithin_inter_of_mem' hwN] using hmin'
    have hAw := hreg w ⟨hw.1, hwV⟩
    obtain ⟨a, ha⟩ := normal_of_localMin (hf.hasStrictFDerivAt (by simp)) hAw hmin''
    have hinv := (gramInvertible (A w) hAw).inverse_apply_self a
    have hl : lift (x, w) = (w, a) := by
      change (w, (Q w).inverse (A w (w - x))) = (w, a)
      rw [← ha]
      exact congrArg (Prod.mk w) hinv
    refine ⟨hTS ⟨(hball hx).1, (hball hw.2).1⟩, ?_⟩
    rw [hl]
    change (w - ((A w)†) a, f w) = (x, 0)
    rw [hwzero, ha, sub_sub_cancel]
  have hyc := hcoord y hy hymin
  have hzc := hcoord z hz hzmin
  exact congrArg Prod.fst (hinj hyc.1 hzc.1 (hyc.2.trans hzc.2.symm))

end OMA.Mo249540

open OMA.Mo249540 in
theorem OMA.solution : type_of% @OMA.S_mo_249540.main := by
  intro n M hM p hp
  obtain ⟨W, hW, m, f, hf, hreg, heq⟩ := hM p hp
  let V := interior W
  have hpV : p ∈ V := mem_interior_iff_mem_nhds.mpr hW
  have hsub : V ⊆ W := interior_subset
  have hregV : ∀ y ∈ M ∩ V, Surjective (fderiv ℝ f y) :=
    fun y hy => hreg y ⟨hy.1, hsub hy.2⟩
  have heqV : M ∩ V = {y | f y = 0} ∩ V := by
    rw [← inter_eq_self_of_subset_right hsub, ← inter_assoc, heq, inter_assoc,
      inter_eq_self_of_subset_right hsub]
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨r, hr, hrV, hunique⟩ := locally_unique hf₂ isOpen_interior hpV hp hregV heqV
  let K := closedBall p (r / 2)
  have hKV : K ⊆ V := (closedBall_subset_ball (by linarith : r / 2 < r)).trans hrV
  have hK : M ∩ K = {y | f y = 0} ∩ K := by
    rw [← inter_eq_self_of_subset_right hKV, ← inter_assoc, heqV, inter_assoc,
      inter_eq_self_of_subset_right hKV]
  have hcompact : IsCompact (M ∩ K) := by
    rw [hK, inter_comm]
    exact (isCompact_closedBall _ _).inter_right (isClosed_eq hf.continuous continuous_const)
  have hpK : p ∈ M ∩ K := ⟨hp, mem_closedBall_self (by positivity)⟩
  refine ⟨ball p (r / 4), ball_mem_nhds p (by positivity), fun x hx => ?_⟩
  have hxr : x ∈ ball p r := ball_subset_ball (by linarith) hx
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn ⟨p, hpK⟩
    (continuous_const.dist continuous_id).continuousOn
  have hb₀ : dist x b ≤ dist x p := hmin hpK
  have hnear (z : _) (hz : dist x z ≤ dist x p) : z ∈ K := by
    have htri := dist_triangle z x p
    rw [dist_comm z x] at htri
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have hglobal : IsMinOn (fun z => dist x z) M b := by
    intro z hz
    by_cases hz' : dist x z ≤ dist x p
    · exact hmin ⟨hz, hnear z hz'⟩
    · exact hb₀.trans (le_of_lt (lt_of_not_ge hz'))
  have hbr : b ∈ M ∩ ball p r := ⟨hb.1, closedBall_subset_ball (by linarith) hb.2⟩
  have huniq (y : _) (hy : y ∈ M ∩ ball p r)
      (hlocal : IsLocalMinOn (fun z => dist x z) M y) : y = b :=
    hunique x hxr y hy b hbr hlocal hglobal.localize
  refine ⟨b, hb.1, ?_, fun y hy => huniq y ⟨hy.1, ball_subset_ball (by linarith) hy.2⟩⟩
  intro z hz hne
  refine lt_of_le_of_ne (hglobal hz) fun he => hne (huniq z ⟨hz, ?_⟩ ?_)
  · exact closedBall_subset_ball (by linarith) (hnear z (he.symm.le.trans hb₀))
  · exact IsMinOn.localize (fun w hw => he.symm.le.trans (hglobal hw))
