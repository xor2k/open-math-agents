import OMAStatements.S_mo_251600

open Set Metric Geometry Topology Function

namespace OMA.S_mo_251600

private abbrev Coord (n : ℕ) := Fin n → ℝ

private theorem simplex_chart {D n : ℕ} (K : SimplicialComplex ℝ (Coord D))
    (s : Face K n) :
    ∃ g : Coord n → Coord D, IsEmbedding g ∧
      g '' closedBall 0 1 = convexHull ℝ (s.1 : Set (Coord D)) ∧
      g '' ball 0 1 = intrinsicInterior ℝ (convexHull ℝ (s.1 : Set (Coord D))) := by
  let S := affineSpan ℝ (s.1 : Set (Coord D))
  obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces s.2.1
  let p' : S := ⟨p, subset_affineSpan ℝ _ hp⟩
  let : Nonempty S := ⟨p'⟩
  have hs : Module.finrank ℝ S.direction = n := by
    change Module.finrank ℝ (affineSpan ℝ (s.1 : Set (Coord D))).direction = n
    rw [direction_affineSpan, ← Subtype.range_coe (s := (s.1 : Set (Coord D)))]
    apply (K.indep s.2.1).finrank_vectorSpan
    simpa using s.2.2
  let L : Coord n ≃ₗ[ℝ] S.direction := LinearEquiv.ofFinrankEq _ _ (by
    simp [hs])
  let a := L.toAffineEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p').toAffineEquiv
  let A := (AffineEquiv.toContinuousAffineEquiv a).toHomeomorph
  let H := convexHull ℝ (s.1 : Set (Coord D))
  let T : Set S := Subtype.val ⁻¹' H
  let P : Set (Coord n) := A ⁻¹' T
  have hP : Convex ℝ P :=
    (convex_convexHull ℝ _).affine_preimage (S.subtype.comp a.toAffineMap)
  have hcompact : IsCompact P := A.isCompact_preimage.mpr <|
    S.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
      (s.1.finite_toSet.isCompact_convexHull ℝ)
  have hi : intrinsicInterior ℝ H = (Subtype.val : S → Coord D) '' interior T := by
    unfold H T intrinsicInterior
    rw [affineSpan_convexHull]
  have hne : (interior P).Nonempty := by
    rw [← A.preimage_interior, ← A.image_symm, image_nonempty]
    rw [← image_nonempty (f := (Subtype.val : S → Coord D)), ← hi]
    exact (intrinsicInterior_nonempty (convex_convexHull ℝ _)).2
      ⟨p, subset_convexHull ℝ _ hp⟩
  obtain ⟨h, ho, hc, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hP hne hcompact.isBounded
  rw [hcompact.isClosed.closure_eq] at hc
  let j : S → Coord D := Subtype.val
  refine ⟨j ∘ A ∘ h.symm, IsEmbedding.subtypeVal.comp (A.isEmbedding.comp h.symm.isEmbedding),
    ?_, ?_⟩
  · rw [image_comp j (⇑A ∘ ⇑h.symm), image_comp (⇑A) (⇑h.symm), ← hc,
      h.image_symm, h.preimage_image, A.image_preimage]
    exact image_preimage_eq_of_subset (by
      rw [Subtype.range_coe_subtype]
      exact convexHull_subset_affineSpan _)
  · rw [image_comp j (⇑A ∘ ⇑h.symm), image_comp (⇑A) (⇑h.symm), ← ho,
      h.image_symm, h.preimage_image, ← A.preimage_interior, A.image_preimage, hi]

section Barycentric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Barycentric coordinate arguments from PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H2.
private theorem mem_intrinsicInterior_convexHull_iff_pos {s : Finset E}
    (hs : s.Nonempty) (hind : AffineIndependent ℝ ((↑) : s → E))
    {w : E → ℝ} (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • i) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ↔
      ∀ i ∈ s, 0 < w i := by
  classical
  obtain ⟨p, hp⟩ := hs
  let S := affineSpan ℝ (s : Set E)
  let p' : S := ⟨p, subset_affineSpan ℝ (s : Set E) hp⟩
  let : Nonempty (s : Set E) := ⟨⟨p, hp⟩⟩
  let : Nonempty S := ⟨p'⟩
  let e : S.direction ≃ᵃⁱ[ℝ] S := AffineIsometryEquiv.vaddConst ℝ p'
  let f : S.direction →ᵃ[ℝ] E := S.subtype.comp e.toAffineEquiv.toAffineMap
  let v : s → S.direction := fun i => e.symm ⟨i, subset_affineSpan ℝ (s : Set E) i.property⟩
  have hv (i : s) : f (v i) = (i : E) := by
    change (↑(e (e.symm ⟨i, subset_affineSpan ℝ (s : Set E) i.property⟩)) : E) = i
    rw [e.apply_symm_apply]
  have hv' : f ∘ v = ((↑) : s → E) := funext hv
  have hfi : Function.Injective f := S.subtype_injective.comp e.injective
  have hfv : f '' range v = (s : Set E) := by
    rw [← Set.range_comp, hv']
    exact Subtype.range_coe_subtype
  have hpre : range v = e.toAffineEquiv ⁻¹' (((↑) : S → E) ⁻¹' (s : Set E)) := by
    ext z
    change z ∈ range v ↔ f z ∈ (s : Set E)
    constructor
    · rintro ⟨i, rfl⟩
      rw [hv]
      exact i.property
    · intro hz
      exact ⟨⟨f z, hz⟩, hfi (hv ⟨f z, hz⟩)⟩
  let b : AffineBasis s ℝ S.direction := ⟨v, by
    apply AffineIndependent.of_comp f
    rwa [hv'], by
    rw [hpre, ← AffineSubspace.comap_span, affineSpan_coe_preimage_eq_top,
      AffineSubspace.comap_top]⟩
  have hfconv : f ⁻¹' convexHull ℝ (s : Set E) = convexHull ℝ (range b) := by
    change _ = convexHull ℝ (range v)
    calc
      _ = f ⁻¹' (f '' convexHull ℝ (range v)) := by rw [f.image_convexHull, hfv]
      _ = _ := Set.preimage_image_eq _ hfi
  let z := Finset.univ.affineCombination ℝ b (fun i : s => w i)
  have hsum : (∑ i : s, w i) = 1 := (Finset.sum_coe_sort s w).trans hw
  have hfz : f z = ∑ i ∈ s, w i • i := by
    dsimp only [z]
    rw [Finset.map_affineCombination _ _ _ hsum f,
      Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    change (∑ i : s, w i • f (v i)) = _
    simp only [hv]
    exact Finset.sum_coe_sort s (fun i => w i • i)
  rw [← hfz, intrinsicInterior, affineSpan_convexHull]
  change e z ∈ Subtype.val ⁻¹'
    (Subtype.val '' interior (((↑) : S → E) ⁻¹' convexHull ℝ (s : Set E))) ↔ _
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  change z ∈ e.toHomeomorph ⁻¹'
    interior (((↑) : S → E) ⁻¹' convexHull ℝ (s : Set E)) ↔ _
  rw [e.toHomeomorph.preimage_interior]
  change z ∈ interior (f ⁻¹' convexHull ℝ (s : Set E)) ↔ _
  rw [hfconv, b.interior_convexHull]
  change (∀ i : s, 0 < b.coord i z) ↔ _
  have hcoord (i : s) : b.coord i z = w i :=
    b.coord_apply_combination_of_mem (Finset.mem_univ i) hsum
  simp only [hcoord, Subtype.forall]

private theorem exists_subface_containing {K : SimplicialComplex ℝ E} {t : Finset E} {x : E}
    (ht : t ∈ K.faces) (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ⊆ t, s ∈ K.faces ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.1 hxt
  let s := t.filter fun i => 0 < w i
  have hst : s ⊆ t := Finset.filter_subset _ _
  have hz (i : E) (hi : i ∈ t) (his : i ∉ s) : w i = 0 :=
    le_antisymm (le_of_not_gt fun hh => his (Finset.mem_filter.mpr ⟨hi, hh⟩)) (hw₀ i hi)
  have hws : ∑ i ∈ s, w i = 1 := (Finset.sum_subset hst hz).trans hw₁
  have hxs : ∑ i ∈ s, w i • i = x :=
    (Finset.sum_subset hst fun i hi his => by rw [hz i hi his, zero_smul]).trans hwx
  have hsne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hws
  have hs := K.down_closed ht hst hsne
  refine ⟨s, hst, hs, ?_⟩
  rw [← hxs]
  exact (mem_intrinsicInterior_convexHull_iff_pos hsne (K.indep hs) hws).2
    (fun i hi => (Finset.mem_filter.1 hi).2)

private theorem carrierFace_subset {K : SimplicialComplex ℝ E} {s t : Finset E} {x : E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  have hx' : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨intrinsicInterior_subset hx, hxt⟩
  obtain ⟨w, _, hw, hwx⟩ := Finset.mem_convexHull'.1 hx'
  let v : E → ℝ := ((s ∩ t : Finset E) : Set E).indicator w
  have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
  have hv : ∑ i ∈ s, v i = 1 := (Finset.sum_indicator_subset w hsub).trans hw
  have hvx : ∑ i ∈ s, v i • i = x :=
    (Finset.sum_indicator_subset_of_eq_zero w (fun i r => r • i) hsub
      (fun i => zero_smul ℝ i)).trans hwx
  have hvpos := (mem_intrinsicInterior_convexHull_iff_pos
    (K.nonempty_of_mem_faces hs) (K.indep hs) hv).1 (hvx.symm ▸ hx)
  intro i hi
  by_contra hni
  exact (ne_of_gt (hvpos i hi)) (by simp [v, hni])

end Barycentric

private theorem characteristic_map {D n : ℕ} {K : SimplicialComplex ℝ (Coord D)}
    {X : Type*} [TopologicalSpace X] (e : K.space ≃ₜ X) (s : Face K n) :
    ∃ p : PartialEquiv (Coord n) X, p.source = ball 0 1 ∧
      ContinuousOn p (closedBall 0 1) ∧ ContinuousOn p.symm p.target ∧
      InjOn p (closedBall 0 1) ∧
      p '' closedBall 0 1 = e '' (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set (Coord D))) ∧
      p '' ball 0 1 = e '' (Subtype.val ⁻¹' intrinsicInterior ℝ
        (convexHull ℝ (s.1 : Set (Coord D)))) := by
  classical
  obtain ⟨g, hg, hgC, hgO⟩ := simplex_chart K s
  have hspace (x : Coord n) (hx : x ∈ closedBall 0 1) : g x ∈ K.space :=
    K.convexHull_subset_space s.2.1 (hgC ▸ mem_image_of_mem g hx)
  have hzero : (0 : Coord n) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  let f (x : Coord n) : X :=
    if hx : x ∈ closedBall 0 1 then e ⟨g x, hspace x hx⟩ else e ⟨g 0, hspace 0 hzero⟩
  have hval {x : Coord n} (hx : x ∈ closedBall 0 1) : (e.symm (f x) : Coord D) = g x := by
    simp only [f, dif_pos hx, e.symm_apply_apply]
  have hcont : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closedBall 0 1 : Set (Coord n)).domRestrict f =
        fun (x : (closedBall 0 1 : Set (Coord n))) => e ⟨g x, hspace x x.2⟩ := by
      funext x
      simp only [domRestrict, f, dif_pos x.2]
    rw [heq]
    exact e.continuous.comp ((hg.continuous.comp continuous_subtype_val).subtype_mk _)
  have hinj : InjOn f (closedBall 0 1) := by
    intro x hx y hy hxy
    apply hg.injective
    rw [← hval hx, hxy, hval hy]
  let p := (hinj.mono ball_subset_closedBall).toPartialEquiv
  have hsource : p.source = ball 0 1 := rfl
  have hinv : ContinuousOn p.symm p.target := by
    rw [continuousOn_iff_continuous_domRestrict, hg.continuous_iff]
    have heq : g ∘ p.target.domRestrict p.symm = fun (x : p.target) => (e.symm x : Coord D) := by
      funext x
      have hx := p.map_target x.2
      rw [hsource] at hx
      change g (p.symm x) = (e.symm x : Coord D)
      rw [← hval (ball_subset_closedBall hx)]
      exact congrArg (fun y : X => (e.symm y : Coord D)) (p.right_inv x.2)
    rw [heq]
    exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)
  have himage {U : Set (Coord n)} (hU : U ⊆ closedBall 0 1) :
      p '' U = e '' (Subtype.val ⁻¹' (g '' U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm (p x), ?_, e.apply_symm_apply _⟩
      change (e.symm (f x) : Coord D) ∈ g '' U
      rw [hval (hU hx)]
      exact mem_image_of_mem g hx
    · rintro ⟨z, ⟨x, hx, hzx⟩, rfl⟩
      refine ⟨x, hx, e.symm.injective (Subtype.ext ?_)⟩
      rw [e.symm_apply_apply]
      exact (hval (hU hx)).trans hzx
  refine ⟨p, hsource, hcont, hinv, hinj, ?_, ?_⟩
  · rw [himage Subset.rfl, hgC]
  · rw [himage ball_subset_closedBall, hgO]

universe u

private abbrev Cell {D : ℕ} (K : SimplicialComplex ℝ (Coord D)) (n : ℕ) :=
  ULift.{u} (Face K n)

private theorem face_index_injective {D : ℕ} (K : SimplicialComplex ℝ (Coord D)) :
    Injective (fun i : Σ n, Cell.{u} K n => i.2.down.1) := by
  rintro ⟨n, s⟩ ⟨m, t⟩ h
  change s.down.1 = t.down.1 at h
  have hn := s.down.2.2
  have hm := t.down.2.2
  rw [h] at hn
  have heq : n = m := by omega
  subst m
  have hst : s = t := ULift.down_injective (Subtype.ext h)
  cases hst
  rfl

private theorem triangulation_cw {D : ℕ} {K : SimplicialComplex ℝ (Coord D)}
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.1 : Set (Coord D))))
    {X : Type u} [TopologicalSpace X] (e : K.space ≃ₜ X) :
    ∃ (C : CWComplex (univ : Set X)) (face : ∀ n, C.cell n ≃ Face K n),
      ∀ n i, InjOn (C.map n i) (closedBall 0 1) ∧
        (C.map n i '' closedBall 0 1) =
          e '' (Subtype.val ⁻¹' convexHull ℝ ((face n i).1 : Set (Coord D))) ∧
        (C.map n i '' ball 0 1) =
          e '' (Subtype.val ⁻¹' intrinsicInterior ℝ
            (convexHull ℝ ((face n i).1 : Set (Coord D)))) := by
  classical
  choose p hsource hcont hinv hinj hC hO using fun n (s : Face K n) => characteristic_map e s
  let q : X → Coord D := Subtype.val ∘ e.symm
  have hq : Continuous q := continuous_subtype_val.comp e.symm.continuous
  have transport (U : Set (Coord D)) : e '' (Subtype.val ⁻¹' U) = q ⁻¹' U := by
    change e '' (Subtype.val ⁻¹' U) = e.symm ⁻¹' (Subtype.val ⁻¹' U)
    rw [← e.symm.image_symm]
    rfl
  have hcard {s : Finset (Coord D)} (hs : s ∈ K.faces) : s.card = s.card - 1 + 1 := by
    have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    omega
  have cover : (⋃ (n : ℕ) (s : Cell.{u} K n), p n s.down '' closedBall 0 1) = univ := by
    refine eq_univ_of_forall (fun x => ?_)
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (e.symm x).2
    let i : Cell.{u} K (s.card - 1) := ⟨⟨s, hs, hcard hs⟩⟩
    refine mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨i, ?_⟩⟩
    rw [hC, transport]
    exact hxs
  let C : CWComplex (univ : Set X) :=
    { cell := Cell.{u} K
      map := fun n s => p n s.down
      source_eq := fun n s => hsource n s.down
      continuousOn := fun n s => hcont n s.down
      continuousOn_symm := fun n s => hinv n s.down
      pairwiseDisjoint' := by
        intro a _ b _ hab
        change Disjoint (p a.1 a.2.down '' ball 0 1) (p b.1 b.2.down '' ball 0 1)
        rw [Set.disjoint_left]
        intro x hxa hxb
        simp only [hO, transport, mem_preimage] at hxa hxb
        have hab' := carrierFace_subset a.2.down.2.1 b.2.down.2.1 hxa
          (intrinsicInterior_subset hxb)
        have hba' := carrierFace_subset b.2.down.2.1 a.2.down.2.1 hxb
          (intrinsicInterior_subset hxa)
        exact hab (face_index_injective K (Finset.Subset.antisymm hab' hba'))
      mapsTo' := by
        intro n s
        have hfinite (m : ℕ) : {t : Cell.{u} K m | t.down.1 ⊆ s.down.1}.Finite := by
          have hf : ((fun t : Cell.{u} K m => t.down.1) ⁻¹'
              (s.down.1.powerset : Set (Finset (Coord D)))).Finite :=
            s.down.1.powerset.finite_toSet.preimage
              (Subtype.val_injective.comp ULift.down_injective).injOn
          simpa only [preimage, Finset.mem_coe, Finset.mem_powerset] using hf
        refine ⟨fun m => (hfinite m).toFinset, ?_⟩
        intro x hx
        have hcl := mem_image_of_mem (p n s.down) (sphere_subset_closedBall hx)
        have hnot : p n s.down x ∉ p n s.down '' ball 0 1 := by
          rintro ⟨y, hy, heq⟩
          have hxy := hinj n s.down (ball_subset_closedBall hy) (sphere_subset_closedBall hx) heq
          exact Set.disjoint_left.mp sphere_disjoint_ball hx (hxy ▸ hy)
        rw [hC, transport, mem_preimage] at hcl
        rw [hO, transport, mem_preimage] at hnot
        obtain ⟨t, hts, ht, htO⟩ := exists_subface_containing s.down.2.1 hcl
        have hne : t ≠ s.down.1 := fun h => hnot (h ▸ htO)
        have hlt : t.card < s.down.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hne⟩)
        have hm : t.card - 1 < n := by
          have := s.down.2.2
          have := hcard ht
          omega
        let j : Cell.{u} K (t.card - 1) := ⟨⟨t, ht, hcard ht⟩⟩
        refine mem_iUnion.2
          ⟨_, mem_iUnion.2 ⟨hm, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨?_, ?_⟩⟩⟩⟩
        · exact ((hfinite _).mem_toFinset).mpr hts
        · rw [hC, transport, mem_preimage]
          exact intrinsicInterior_subset htO
      closed' := by
        intro A _ hA
        let f : (Σ n, Cell.{u} K n) → Set X := fun i => p i.1 i.2.down '' closedBall 0 1
        have hf : LocallyFinite f := by
          let index (i : Σ n, Cell.{u} K n) : K.faces := ⟨i.2.down.1, i.2.down.2.1⟩
          have hi : Injective index := fun _ _ h => face_index_injective K (congrArg Subtype.val h)
          simpa only [f, hC, transport, Function.comp_def, index] using
            (hK.preimage_continuous hq).comp_injective hi
        have hc : (⋃ i, f i) = univ := by
          simpa only [f, iUnion_sigma] using cover
        rw [← inter_univ A, ← hc, inter_iUnion]
        exact (hf.subset fun _ => inter_subset_right).isClosed_iUnion (fun i => hA i.1 i.2)
      union' := cover }
  exact ⟨C, fun _ => Equiv.ulift, fun n i => ⟨hinj n i.down, hC n i.down, hO n i.down⟩⟩

end OMA.S_mo_251600

theorem OMA.solution : type_of% @OMA.S_mo_251600.main := by
  intro D K hK X _ e
  exact OMA.S_mo_251600.triangulation_cw hK e
