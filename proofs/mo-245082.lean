import OMAStatements.S_mo_245082

open scoped lp InnerProductSpace

namespace OMA.FourierCoefficient

noncomputable section

open ContinuousLinearMap

private abbrev H (G : Type) := ℓ²(G, ℂ)
private abbrev Pair (E F : Type) := WithLp 2 (E × F)

private def permute {G : Type} (e : G ≃ G) (f : H G) : H G :=
  ⟨fun i => f (e i), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    apply memℓp_gen
    exact e.summable_iff.mpr ((lp.memℓp f).summable hp)⟩

private theorem norm_permute {G : Type} (e : G ≃ G) (f : H G) :
    ‖permute e f‖ = ‖f‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
    (e.tsum_eq (fun i => ‖f i‖ ^ (2 : ENNReal).toReal))

private def shift {G : Type} [Group G] (s : G) : H G ≃ₗᵢ[ℂ] H G where
  toEquiv :=
    { toFun := permute (Equiv.mulLeft s⁻¹)
      invFun := permute (Equiv.mulLeft s)
      left_inv := fun f => lp.ext <| funext fun i => by
        change f (s⁻¹ * (s * i)) = f i
        simp
      right_inv := fun f => lp.ext <| funext fun i => by
        change f (s * (s⁻¹ * i)) = f i
        simp }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := norm_permute _

private theorem shift_apply {G : Type} [Group G] (s : G) (f : H G) (i : G) :
    shift s f i = f (s⁻¹ * i) := rfl

private theorem shift_mul {G : Type} [Group G] (s t : G) (f : H G) :
    shift s (shift t f) = shift (s * t) f :=
  lp.ext <| funext fun i => by simp [shift_apply, mul_assoc]

private theorem shift_one {G : Type} [Group G] (f : H G) : shift (1 : G) f = f :=
  lp.ext <| funext fun i => by simp [shift_apply]

private theorem shift_symm {G : Type} [Group G] (s : G) :
    (shift s).symm = shift s⁻¹ := by
  ext f i
  change f (s * i) = f ((s⁻¹)⁻¹ * i)
  simp

private def delta {G : Type} (s : G) : H G := by
  classical
  exact lp.single 2 s 1

private theorem shift_delta {G : Type} [Group G] (s t : G) :
    shift s (delta t) = delta (s * t) := by
  classical
  apply lp.ext
  funext i
  have h : s⁻¹ * i = t ↔ i = s * t := by
    constructor
    · intro h
      rw [← h, mul_inv_cancel_left]
    · rintro rfl
      simp
  simp [shift_apply, delta, lp.single_apply, Pi.single_apply, h]

private theorem coefficient_eq_inner {G : Type} [Group G] (x y : H G) (s : G) :
    S_mo_245082.coefficient x y s = ⟪y, shift s x⟫_ℂ := by
  rw [S_mo_245082.coefficient, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply', shift_apply]
  rfl

private theorem adjoint_intertwines
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F)
    (h : ∀ x, T (A x) = B (T x)) (x : F) :
    T.adjoint (B x) = A (T.adjoint x) := by
  apply ext_inner_left ℂ
  intro y
  calc
    ⟪y, T.adjoint (B x)⟫_ℂ = ⟪T y, B x⟫_ℂ := T.adjoint_inner_right _ _
    _ = ⟪B (T (A.symm y)), B x⟫_ℂ := by rw [← h, A.apply_symm_apply]
    _ = ⟪T (A.symm y), x⟫_ℂ := B.inner_map_map _ _
    _ = ⟪A.symm y, T.adjoint x⟫_ℂ := (T.adjoint_inner_right _ _).symm
    _ = ⟪y, A (T.adjoint x)⟫_ℂ := by
      rw [← A.inner_map_map (A.symm y) (T.adjoint x), A.apply_symm_apply]

private abbrev K (G : Type) := Pair (H G) (H G)
private abbrev GraphSpace (G : Type) := Pair (H G) (K G)

private def pairShift {G : Type} [Group G] (s : G) : K G ≃ₗᵢ[ℂ] K G :=
  (shift s).withLpProdCongr 2 (shift s)

private def graphShift {G : Type} [Group G] (s : G) : GraphSpace G ≃ₗᵢ[ℂ] GraphSpace G :=
  (shift s).withLpProdCongr 2 (pairShift s)

private def graphVector {G : Type} [Group G] (x w : H G) (s : G) : GraphSpace G :=
  WithLp.toLp 2 (delta s, WithLp.toLp 2 (shift s x, shift s w))

private theorem graphShift_vector {G : Type} [Group G] (x w : H G) (s t : G) :
    graphShift s (graphVector x w t) = graphVector x w (s * t) := by
  change WithLp.toLp 2 (shift s (delta t), WithLp.toLp 2
    (shift s (shift t x), shift s (shift t w))) = _
  rw [shift_delta, shift_mul, shift_mul]
  rfl

private theorem graphShift_symm {G : Type} [Group G] (s : G) :
    (graphShift s).symm = graphShift s⁻¹ := by
  ext1 a
  change WithLp.toLp 2 ((shift s).symm a.fst, WithLp.toLp 2
    ((shift s).symm a.snd.fst, (shift s).symm a.snd.snd)) =
    WithLp.toLp 2 (shift s⁻¹ a.fst, WithLp.toLp 2
    (shift s⁻¹ a.snd.fst, shift s⁻¹ a.snd.snd))
  rw [shift_symm]

private def graph {G : Type} [Group G] (x w : H G) : Submodule ℂ (GraphSpace G) :=
  (Submodule.span ℂ (Set.range (graphVector x w))).topologicalClosure

private theorem graph_mem {G : Type} [Group G] (x w : H G) (s : G) :
    graphVector x w s ∈ graph x w :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, rfl⟩)

private theorem graph_invariant {G : Type} [Group G] (x w : H G) (s : G)
    {a : GraphSpace G} (ha : a ∈ graph x w) : graphShift s a ∈ graph x w := by
  let L := Submodule.span ℂ (Set.range (graphVector x w))
  suffices Set.MapsTo (graphShift s) (L : Set (GraphSpace G)) L from
    this.closure (graphShift s).continuous ha
  change L ≤ L.comap (graphShift s).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  change graphShift s (graphVector x w t) ∈ L
  rw [graphShift_vector]
  exact Submodule.subset_span ⟨_, rfl⟩

private def graphAction {G : Type} [Group G] (x w : H G) (s : G) :
    graph x w ≃ₗᵢ[ℂ] graph x w where
  toFun a := ⟨graphShift s a, graph_invariant x w s a.property⟩
  invFun a := ⟨graphShift s⁻¹ a, graph_invariant x w s⁻¹ a.property⟩
  left_inv a := Subtype.ext (by
    change graphShift s⁻¹ (graphShift s (a : GraphSpace G)) = a
    rw [← graphShift_symm, LinearIsometryEquiv.symm_apply_apply])
  right_inv a := Subtype.ext (by
    change graphShift s (graphShift s⁻¹ (a : GraphSpace G)) = a
    rw [← graphShift_symm, LinearIsometryEquiv.apply_symm_apply])
  map_add' a b := Subtype.ext (map_add (graphShift s) (a : GraphSpace G) (b : GraphSpace G))
  map_smul' c a := Subtype.ext (map_smul (graphShift s) c (a : GraphSpace G))
  norm_map' a := (graphShift s).norm_map (a : GraphSpace G)

private def coordinateVector {G : Type} [Group G] (x : H G) (t : G) : H G :=
  ⟨fun s => star (x (s⁻¹ * t)), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    apply memℓp_gen
    simp only [norm_star]
    exact ((Equiv.inv G).trans (Equiv.mulRight t)).summable_iff.mpr
      ((lp.memℓp x).summable hp)⟩

private theorem inner_coordinate_delta {G : Type} [Group G] (x : H G) (s t : G) :
    ⟪coordinateVector x t, delta s⟫_ℂ = shift s x t := by
  classical
  rw [delta, lp.inner_single_right, RCLike.inner_apply', shift_apply]
  change star (star (x (s⁻¹ * t))) * 1 = _
  simp

private theorem graph_coordinates {G : Type} [Group G] (x w : H G)
    (a : graph x w) (t : G) :
    (a : GraphSpace G).snd.fst t = ⟪coordinateVector x t, (a : GraphSpace G).fst⟫_ℂ ∧
    (a : GraphSpace G).snd.snd t = ⟪coordinateVector w t, (a : GraphSpace G).fst⟫_ℂ := by
  let F : GraphSpace G →L[ℂ] H G := WithLp.fstL 2 ℂ _ _
  let S : GraphSpace G →L[ℂ] K G := WithLp.sndL 2 ℂ _ _
  let L : K G →L[ℂ] H G := WithLp.fstL 2 ℂ _ _
  let R : K G →L[ℂ] H G := WithLp.sndL 2 ℂ _ _
  let eval : H G →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : G => ℂ) 2 t
  have eqOnGraph (f g : GraphSpace G →L[ℂ] ℂ)
      (h : ∀ s, f (graphVector x w s) = g (graphVector x w s)) :
      f a = g a := by
    have hle : graph x w ≤ f.eqLocus g :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
        rintro _ ⟨s, rfl⟩
        exact h s)) (f.isClosed_eqLocus g)
    exact hle a.property
  exact ⟨eqOnGraph (eval ∘L L ∘L S) (innerSL ℂ (coordinateVector x t) ∘L F)
      (fun s => (inner_coordinate_delta x s t).symm),
    eqOnGraph (eval ∘L R ∘L S) (innerSL ℂ (coordinateVector w t) ∘L F)
      (fun s => (inner_coordinate_delta w s t).symm)⟩

private theorem graph_first_injective {G : Type} [Group G] (x w : H G) :
    Function.Injective ((WithLp.fstL 2 ℂ (H G) (K G)) ∘L (graph x w).subtypeL) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  change (a : GraphSpace G).fst = 0 at ha
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact ha
  · change (a : GraphSpace G).snd = 0
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change (a : GraphSpace G).snd.fst = 0
      apply lp.ext
      funext t
      simpa [ha] using (graph_coordinates x w a t).1
    · change (a : GraphSpace G).snd.snd = 0
      apply lp.ext
      funext t
      simpa [ha] using (graph_coordinates x w a t).2

/-- The two projections of the closed graph yield a bounded intertwiner whose range
closure contains the orbit of the given pair. -/
private theorem exists_intertwiner {G : Type} [Group G] (x w : H G) :
    ∃ T : H G →L[ℂ] K G,
      (∀ s f, T (shift s f) = pairShift s (T f)) ∧
      ∀ s, WithLp.toLp 2 (shift s x, shift s w) ∈ T.range.topologicalClosure := by
  let L := graph x w
  have : IsClosed (L : Set (GraphSpace G)) := Submodule.isClosed_topologicalClosure _
  let J : L →L[ℂ] H G := WithLp.fstL 2 ℂ _ _ ∘L L.subtypeL
  let F : L →L[ℂ] K G := WithLp.sndL 2 ℂ _ _ ∘L L.subtypeL
  let Jstar := adjoint (𝕜 := ℂ) (E := ↥L) (F := ↥(H G)) J
  let T : H G →L[ℂ] K G := F ∘L Jstar
  have hJ : ∀ s a, J (graphAction x w s a) = shift s (J a) := fun _ _ => rfl
  have hF : ∀ s a, F (graphAction x w s a) = pairShift s (F a) := fun _ _ => rfl
  have hd : Jstar.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range, adjoint_adjoint]
    exact LinearMap.ker_eq_bot.mpr (graph_first_injective x w)
  refine ⟨T, ?_, ?_⟩
  · intro s f
    change F (Jstar (shift s f)) = pairShift s (F (Jstar f))
    have hJs := adjoint_intertwines (E := ↥L) (F := ↥(H G))
      J (graphAction x w s) (shift s) (hJ s) f
    change Jstar (shift s f) = graphAction x w s (Jstar f) at hJs
    rw [hJs, hF]
  · intro s
    let a : L := ⟨graphVector x w s, graph_mem x w s⟩
    have ha : a ∈ Jstar.range.topologicalClosure := by simp [hd]
    change F a ∈ closure (T.range : Set (K G))
    exact map_mem_closure F.continuous ha (by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, rfl⟩)

section Polar

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The isometry of the polar decomposition, composed with projection onto the
closure of the range, is a contraction and intertwines the actions on that closure. -/
private theorem polar_contraction (T : E →L[ℂ] F) :
    ∃ U : F →L[ℂ] E,
      (∀ b, ‖U b‖ ≤ ‖b‖) ∧
      (∀ b a, a ∈ T.range.topologicalClosure → ⟪U b, U a⟫_ℂ = ⟪b, a⟫_ℂ) ∧
      ∀ (A : E ≃ₗᵢ[ℂ] E) (B : F ≃ₗᵢ[ℂ] F),
        (∀ x, T (A x) = B (T x)) →
        ∀ a, a ∈ T.range.topologicalClosure → U (B a) = A (U a) := by
  let P := T.adjoint ∘L T
  have hP : 0 ≤ P := (nonneg_iff_isPositive P).2 T.isPositive_adjoint_comp_self
  let S := CFC.sqrt P
  have hS : S.adjoint ∘L S = P := by
    have hstar : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
    rw [star_eq_adjoint] at hstar
    rw [hstar]
    exact CFC.sqrt_mul_sqrt_self P hP
  have hnorm (a : E) : ‖S a‖ = ‖T a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      S.apply_norm_sq_eq_inner_adjoint_right, T.apply_norm_sq_eq_inner_adjoint_right, hS]
  let C := T.range.topologicalClosure
  have : IsClosed (C : Set F) := Submodule.isClosed_topologicalClosure _
  let e : E →L[ℂ] C := T.codRestrict C (fun a =>
    T.range.le_topologicalClosure ⟨a, rfl⟩)
  have he : DenseRange e := by
    intro b
    rw [closure_subtype]
    have hr : Subtype.val '' Set.range e = Set.range T := by
      rw [← Set.range_comp]
      rfl
    rw [hr]
    exact b.property
  let V := S.toLinearMap.extendOfNorm e.toLinearMap
  have hV (a : E) : V (e a) = S a :=
    LinearMap.extendOfNorm_eq he ⟨1, fun a => by simp [hnorm a, e]⟩ a
  have hVi (b : C) : ‖V b‖ = ‖b‖ := by
    refine he.induction_on (p := fun c => ‖V c‖ = ‖c‖) b
      (isClosed_eq V.continuous.norm continuous_norm) fun a => ?_
    rw [hV]
    exact hnorm a
  let U := V ∘L C.orthogonalProjectionOnto
  have hUT (a : E) : U (T a) = S a := by
    change V (C.orthogonalProjectionOnto (T a)) = S a
    rw [← hV a]
    exact congrArg V (C.orthogonalProjectionOnto_mem_subspace_eq_self (e a))
  refine ⟨U, ?_, ?_, ?_⟩
  · intro b
    change ‖V (C.orthogonalProjectionOnto b)‖ ≤ ‖b‖
    rw [hVi]
    exact C.norm_orthogonalProjectionOnto_apply_le b
  · intro b a ha
    let aC : C := ⟨a, ha⟩
    have hproj : C.orthogonalProjectionOnto a = aC :=
      C.orthogonalProjectionOnto_mem_subspace_eq_self aC
    change ⟪V (C.orthogonalProjectionOnto b), V (C.orthogonalProjectionOnto a)⟫_ℂ = _
    rw [hproj, (LinearMap.norm_map_iff_inner_map_map V).mp hVi]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right aC b
  · intro A B h a ha
    let A' : E →L[ℂ] E := A
    have hcomm : Commute P A' := by
      change P * A' = A' * P
      apply ContinuousLinearMap.ext
      intro b
      change T.adjoint (T (A b)) = A (T.adjoint (T b))
      rw [h, adjoint_intertwines T A B h]
    have hcommS : Commute S A' := by
      rw [show S = CFC.sqrt P from rfl, CFC.sqrt_eq_cfc]
      exact hcomm.cfc_nnreal NNReal.sqrt
    have hEq : Set.EqOn (fun a => U (B a)) (fun a => A (U a)) (Set.range T) := by
      rintro _ ⟨b, rfl⟩
      change U (B (T b)) = A (U (T b))
      rw [← h, hUT, hUT]
      exact DFunLike.congr_fun hcommS.eq b
    exact hEq.closure (U.continuous.comp B.continuous) (A.continuous.comp U.continuous) ha

end Polar

end

end OMA.FourierCoefficient

open OMA.FourierCoefficient in
theorem OMA.solution : type_of% @OMA.S_mo_245082.main := by
  intro G _ x w
  obtain ⟨T, hT, hRange⟩ := exists_intertwiner x w
  obtain ⟨U, hnorm, hinner, hshift⟩ := polar_contraction T
  let a : K G := WithLp.toLp 2 (x, w)
  have ha : a ∈ T.range.topologicalClosure := by
    simpa only [shift_one] using hRange (1 : G)
  have hCoeff (b : K G) (s : G) :
      S_mo_245082.coefficient (U a) (U b) s =
        ⟪b.fst, shift s x⟫_ℂ + ⟪b.snd, shift s w⟫_ℂ := by
    rw [coefficient_eq_inner, ← hshift (shift s) (pairShift s) (hT s) a ha]
    rw [hinner b (pairShift s a) (hRange s), WithLp.prod_inner_apply]
    rfl
  refine ⟨U a, ?_, ?_⟩
  · intro s
    rw [hCoeff a s, coefficient_eq_inner, coefficient_eq_inner]
    rfl
  · intro y z
    let b : K G := WithLp.toLp 2 (y, -z)
    refine ⟨U b, ?_, ?_⟩
    · calc
        ‖U b‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm b) 2
        _ = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖y‖ ^ 2 + ‖-z‖ ^ 2 = _
          rw [norm_neg]
    · intro s
      rw [hCoeff b s, coefficient_eq_inner, coefficient_eq_inner]
      change ⟪y, shift s x⟫_ℂ + ⟪-z, shift s w⟫_ℂ =
        ⟪y, shift s x⟫_ℂ - ⟪z, shift s w⟫_ℂ
      rw [inner_neg_left, sub_eq_add_neg]
