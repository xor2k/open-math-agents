import OMAStatements.S_mo_422540

open OMA.S_mo_422540 MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace

namespace OMA.S_mo_422540.RadonAux

variable {n : ℕ}

lemma transport (u w : UnitNormal n) (e : Euc n ≃ₗᵢ[ℝ] Euc n)
    (he : e u.val = -w.val) (g : Euc n → ℝ) (r : ℝ) :
    (∫ x in closedBall (0 : NormalSpace u) r, g (e x.val)) =
    ∫ y in closedBall (0 : NormalSpace w) r, g y.val := by
  have hm : (NormalSpace u).map e.toLinearEquiv.toLinearMap = NormalSpace w := by
    unfold NormalSpace
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
    change (ℝ ∙ e u.val)ᗮ = _
    rw [he]
    ext x
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  let l := (e.submoduleMap (NormalSpace u)).trans (LinearIsometryEquiv.ofEq _ _ hm)
  have hp : l ⁻¹' closedBall (0 : NormalSpace w) r =
      closedBall (0 : NormalSpace u) r := by
    ext x
    simp [mem_closedBall]
  have hi := l.measurePreserving.setIntegral_preimage_emb
    l.toHomeomorph.measurableEmbedding (fun y => g y.val) (closedBall 0 r)
  rw [hp] at hi
  exact hi

noncomputable def refl (z x : Euc n) : Euc n :=
  -(2 • (⟪z, x⟫ / (max 1 ‖z‖) ^ 2) • z - x)

lemma refl_eq (z x : Euc n) (hz : 1 ≤ ‖z‖) :
    refl z x = (ℝ ∙ z)ᗮ.reflection x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [refl, max_eq_right hz]

lemma refl_cont : Continuous (fun p : Euc n × Euc n => refl p.1 p.2) := by
  unfold refl
  fun_prop (disch := intros; positivity)

set_option maxHeartbeats 350000 in
lemma continuous_within {f : Euc n → ℝ} (hf : Continuous f) (r : ℕ) :
    Continuous (fun p : UnitNormal n × ℝ => radonWithin f p.1 p.2 r) := by
  rw [continuous_iff_continuousAt]
  intro p
  let u := p.1
  let F : Euc n × ℝ → NormalSpace u → ℝ := fun q x =>
    f (q.2 • q.1 + refl (u.val + q.1) x.val)
  have hc : Continuous F.uncurry := by
    have h₁ : Continuous (fun t : (Euc n × ℝ) × NormalSpace u =>
        t.1.2 • t.1.1) := by fun_prop
    have h₂ : Continuous (fun t : (Euc n × ℝ) × NormalSpace u =>
        (u.val + t.1.1, t.2.val)) := by fun_prop
    have h₃ := (refl_cont (n := n)).comp h₂
    have h₄ := hf.comp (h₁.add h₃)
    exact h₄
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_closedBall (0 : NormalSpace u) (r : ℝ))
  have hq : Continuous (fun q : UnitNormal n × ℝ => (q.1.val, q.2)) := by fun_prop
  apply (hi.comp hq).continuousAt.congr
  have hz : 1 < ‖u.val + p.1.val‖ := by
    change 1 < ‖u.val + u.val‖
    rw [← two_smul ℝ, norm_smul, u.property]
    norm_num
  have hn : Continuous (fun q : UnitNormal n × ℝ => ‖u.val + q.1.val‖) := by fun_prop
  filter_upwards [(hn.tendsto p) (Ioi_mem_nhds hz)] with q h
  let e := (ℝ ∙ (u.val + q.1.val))ᗮ.reflection
  have he : e u.val = -q.1.val := by
    have hh : ‖u.val‖ = ‖-q.1.val‖ := by rw [norm_neg, u.property, q.1.property]
    simpa only [sub_neg_eq_add] using Submodule.reflection_sub hh
  change (∫ x in closedBall (0 : NormalSpace u) (r : ℝ),
    f (q.2 • q.1.val + refl (u.val + q.1.val) x.val)) = _
  simp_rw [refl_eq _ _ (le_of_lt (show 1 < ‖u.val + q.1.val‖ from h))]
  exact transport u q.1 e he (fun y => f (q.2 • q.1.val + y)) r

lemma support_bound {f : Euc n → ℝ} (hc : HasCompactSupport f) :
    ∃ r : ℕ, ∀ (w : UnitNormal n) (b : ℝ),
      Function.support (fun x => f (slice w b x)) ⊆ closedBall 0 (r : ℝ) := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport f) from hc).isBounded.subset_closedBall 0
  obtain ⟨r, hr⟩ := exists_nat_gt R
  refine ⟨r, fun w b x hx => ?_⟩
  have h := hR (subset_tsupport f (show slice w b x ∈ Function.support f from hx))
  rw [mem_closedBall, dist_zero_right] at h ⊢
  refine le_trans ?_ (h.trans hr.le)
  have ho : ⟪b • w.val, x.val⟫ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property,
      mul_zero]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  change ‖x.val‖ ≤ ‖b • w.val + x.val‖
  nlinarith [sq_nonneg ‖b • w.val‖, norm_nonneg (b • w.val + x.val)]

lemma compact_case {f : Euc n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∀ (w : UnitNormal n) (b : ℝ), Integrable (fun x => f (slice w b x))) ∧
    Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2) := by
  obtain ⟨r, hr⟩ := support_bound hc
  constructor
  · intro w b
    apply (integrableOn_iff_integrable_of_support_subset (hr w b)).mp
    have h : Continuous (fun x => f (slice w b x)) := by unfold slice; fun_prop
    exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · refine (continuous_within hf r).congr fun p => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Classical.byContradiction fun h => hx (hr p.1 p.2 h)

lemma tails_iff (f : Euc n → ℝ) (b : ℝ) :
    LocallyUniformTails f b ↔ TendstoLocallyUniformly
      (fun r w => radonWithin f w b r) (fun w => radon f w b) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε hε u
    obtain ⟨N, U, hu, ht⟩ := h u ε hε
    exact ⟨U, hu, eventually_atTop.2 ⟨N, fun r hr w hw => ht w hw r hr⟩⟩
  · intro h u ε hε
    obtain ⟨U, hu, ht⟩ := h ε hε u
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    exact ⟨N, U, hu, fun w hw r hr => hN r hr w hw⟩

lemma criterion {f : Euc n → ℝ} (b : ℝ) (hpos : ∀ x, 0 ≤ f x)
    (hi : ∀ w : UnitNormal n, Integrable (fun x => f (slice w b x)))
    (hc : ∀ r : ℕ, Continuous (fun w => radonWithin f w b r)) :
    Continuous (fun w => radon f w b) ↔ LocallyUniformTails f b := by
  rw [tails_iff]
  constructor
  · intro h
    refine Monotone.tendstoLocallyUniformly_of_forall_tendsto hc ?_ h ?_
    · intro r s hrs w
      exact setIntegral_mono_set (hi w).integrableOn
        (Eventually.of_forall fun x => hpos _)
        (closedBall_subset_closedBall (Nat.cast_le.mpr hrs)).eventuallyLE
    · intro w
      have hm : Monotone (fun r : ℕ => closedBall (0 : NormalSpace w) (r : ℝ)) :=
        fun _ _ hrs => closedBall_subset_closedBall (Nat.cast_le.mpr hrs)
      have ht := tendsto_setIntegral_of_monotone
        (fun _ => measurableSet_closedBall) hm (hi w).integrableOn
      rw [iUnion_closedBall_nat, Measure.restrict_univ] at ht
      exact ht
  · intro h
    exact h.continuous (Eventually.of_forall hc).frequently

end OMA.S_mo_422540.RadonAux

theorem OMA.solution : type_of% @OMA.S_mo_422540.main := by
  constructor
  · intro n f hf hc
    exact RadonAux.compact_case hf hc
  · intro n f hf hpos b hi
    apply RadonAux.criterion b hpos hi
    intro r
    have hq : Continuous (fun w : UnitNormal n => (w, b)) := by fun_prop
    have hc := (RadonAux.continuous_within hf r).comp hq
    exact hc
