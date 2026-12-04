import OMAStatements.S_mo_46870
open OMA.S_mo_46870
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma mo46870_shift_sq (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (u : T.domain) : ‖shift T u‖ ^ 2 = ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 := by
  have hc := inner_conj_symm (𝕜 := ℂ) (u : E) (T u)
  rw [hs u u] at hc
  have hi : (⟪(u : E), T u⟫_ℂ).im = 0 := by
    have hh := congrArg Complex.im hc
    change -(⟪(u : E), T u⟫_ℂ).im = (⟪(u : E), T u⟫_ℂ).im at hh
    linarith
  have hz : RCLike.re (Complex.I * ⟪T u, (u : E)⟫_ℂ) = 0 := by
    rw [hs u u]
    change (Complex.I * ⟪(u : E), T u⟫_ℂ).re = 0
    simp [Complex.mul_re, hi]
  rw [shift, norm_add_sq (𝕜 := ℂ), inner_smul_right, hz, norm_smul, Complex.norm_I,
    one_mul]
  ring

lemma mo46870_commutator (T : E →ₗ.[ℂ] E) (hT : T.IsClosable)
    (A C : E →L[ℂ] E) (h : CommutesUpTo T A C) :
    CommutesUpTo T.closure A C := by
  let F : E × E → E × E := fun p => (A p.1, A p.2 + C p.1)
  have hc : Continuous F :=
    (A.continuous.comp continuous_fst).prodMk
      ((A.continuous.comp continuous_snd).add (C.continuous.comp continuous_fst))
  have hm : Set.MapsTo F (T.graph : Set (E × E)) (T.graph : Set (E × E)) := by
    intro p hp
    obtain ⟨u, hu, hTu⟩ := (T.mem_graph_iff).mp hp
    obtain ⟨v, hv, hTv⟩ := h u
    apply (T.mem_graph_iff).mpr
    exact ⟨v, by simpa only [F, ← hu] using hv, by simpa only [F, ← hTu, ← hu] using hTv⟩
  have hg : (T.closure.graph : Set (E × E)) = closure (T.graph : Set (E × E)) := by
    unfold LinearPMap.closure
    rw [dif_pos hT]
    exact congrArg (fun G : Submodule ℂ (E × E) => (G : Set (E × E)))
      (Exists.choose_spec hT).symm
  intro u
  have hu : ((u : E), T.closure u) ∈ T.closure.graph :=
    T.closure.mem_graph_iff.mpr ⟨u, rfl, rfl⟩
  have hv := hm.closure hc (show ((u : E), T.closure u) ∈ closure (T.graph : Set (E × E)) by
    rwa [← hg])
  rw [← hg] at hv
  exact T.closure.mem_graph_iff.mp hv

variable [CompleteSpace E]

lemma mo46870_inverse (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hd : DenseRange (shift T)) :
    ∃ R : E →L[ℂ] E, ∀ u : T.domain, R (shift T u) = (u : E) := by
  let L : T.domain →ₗ[ℂ] E :=
    { toFun := shift T
      map_add' := by
        intro u v
        simp only [shift, LinearPMap.map_add, Submodule.coe_add, smul_add]
        abel
      map_smul' := by
        intro c u
        simp [shift, LinearPMap.map_smul, smul_add, smul_comm Complex.I c] }
  have hnorm (u : T.domain) : ‖(u : E)‖ ≤ ‖L u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(u : E)‖ ^ 2 ≤ ‖shift T u‖ ^ 2
    rw [mo46870_shift_sq T hs]
    linarith [sq_nonneg ‖T u‖]
  have hL : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply Subtype.ext
    have h := hnorm (u - v)
    rwa [map_sub, huv, sub_self, norm_zero, norm_le_zero_iff] at h
  let e := LinearEquiv.ofInjective L hL
  let F : L.range →ₗ[ℂ] E := T.domain.subtype.comp e.symm.toLinearMap
  have he (y : L.range) : L (e.symm y) = (y : E) :=
    congrArg Subtype.val (e.apply_symm_apply y)
  let B : L.range →L[ℂ] E := F.mkContinuous 1 (by
    intro y
    rw [one_mul]
    change ‖(e.symm y : E)‖ ≤ ‖(y : E)‖
    rw [← he y]
    exact hnorm (e.symm y))
  have hd' : DenseRange L.range.subtypeL := by
    refine Dense.mono ?_ hd
    rintro _ ⟨u, rfl⟩
    exact ⟨e u, rfl⟩
  have hi' : IsUniformInducing L.range.subtypeL := by
    exact (show Isometry (⇑L.range.subtypeL) from fun _ _ => rfl).isUniformInducing
  refine ⟨B.extend L.range.subtypeL, fun u => ?_⟩
  change (B.extend L.range.subtypeL) (L.range.subtypeL (e u)) = (u : E)
  rw [B.extend_eq hd' hi']
  change (e.symm (e u) : E) = (u : E)
  rw [e.symm_apply_apply]

lemma mo46870_compact (T : E →ₗ.[ℂ] E)
    (hs : ∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ)
    (hd : DenseRange (shift T)) (R : E →L[ℂ] E)
    (hR : ∀ u : T.domain, R (shift T u) = (u : E)) :
    IsCompactOperator R ↔ TotallyBounded
      {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1} := by
  let S : Set E := {x : E | ∃ u : T.domain, (u : E) = x ∧
    ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1}
  let U : Set E := Metric.ball 0 1
  have hU (u : T.domain) : shift T u ∈ U ↔ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1 := by
    change dist (shift T u) 0 < 1 ↔ _
    rw [dist_zero_right, ← mo46870_shift_sq T hs]
    constructor <;> intro h <;> nlinarith [norm_nonneg (shift T u)]
  have himage : R '' (U ∩ Set.range (shift T)) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨hy, u, rfl⟩, rfl⟩
      exact ⟨u, (hR u).symm, (hU u).mp hy⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨shift T u, ⟨(hU u).mpr hu, ⟨u, rfl⟩⟩, hR u⟩
  have hcompact :
      IsCompactOperator R ↔ ∃ K : Set E, IsCompact K ∧ R '' U ⊆ K :=
    isCompactOperator_iff_image_ball_subset_compact R.toLinearMap zero_lt_one
  change IsCompactOperator R ↔ TotallyBounded S
  rw [hcompact]
  constructor
  · rintro ⟨K, hK, hsub⟩
    rw [← himage]
    exact hK.totallyBounded.subset (Set.Subset.trans (Set.image_mono Set.inter_subset_left) hsub)
  · intro hS
    refine ⟨closure S, ?_, ?_⟩
    · exact isCompact_iff_totallyBounded_isComplete.mpr
        ⟨hS.closure, isClosed_closure.isComplete⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hmaps : Set.MapsTo R (U ∩ Set.range (shift T)) S := by
        intro z hz
        rw [← himage]
        exact ⟨z, hz, rfl⟩
      apply hmaps.closure R.continuous
      have hdy : y ∈ closure (Set.range (shift T)) := hd.closure_range ▸ Set.mem_univ y
      rw [mem_closure_iff] at hdy ⊢
      intro V hV hyV
      obtain ⟨z, ⟨hzV, hzU⟩, hzr⟩ := hdy (V ∩ U) (hV.inter Metric.isOpen_ball) ⟨hyV, hy⟩
      exact ⟨z, hzV, hzU, hzr⟩

theorem OMA.solution : type_of% @OMA.S_mo_46870.main := by
  intro E _ _ _ T hT hs hd
  obtain ⟨R, hR⟩ := mo46870_inverse T hs hd
  exact ⟨⟨R, hR, mo46870_compact T hs hd R hR⟩, mo46870_commutator T hT⟩
