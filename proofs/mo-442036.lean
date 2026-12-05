import OMAStatements.S_mo_442036

open OMA.S_mo_442036
open Set Filter TopologicalSpace

namespace SteinNeighborhoods442036

abbrev Holomorphic (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (f : M → ℂ) : Prop :=
  MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
    (modelWithCornersSelf ℂ ℂ) f

abbrev hull (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (L : Set M) : Set M :=
  {x | ∀ f : M → ℂ, Holomorphic n f → ∀ r : ℝ,
    (∀ y ∈ L, ‖f y‖ ≤ r) → ‖f x‖ ≤ r}

lemma stein_iff (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] :
    IsStein (n := n) M ↔
      ({f : M → ℂ | Holomorphic n f} : Set (M → ℂ)).SeparatesPoints ∧
        ∀ L : Set M, IsCompact L → IsCompact (hull n L) :=
  Iff.rfl

lemma subset_hull (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (L : Set M) : L ⊆ hull n L := by
  intro x hx f hf r hr
  exact hr x hx

lemma isClosed_hull (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (L : Set M) : IsClosed (hull n L) := by
  have heq : hull n L =
      ⋂ (f : M → ℂ) (_ : Holomorphic n f) (r : ℝ)
        (_ : ∀ y ∈ L, ‖f y‖ ≤ r), {x : M | ‖f x‖ ≤ r} := by
    ext x
    simp only [hull, mem_setOf_eq, mem_iInter]
  rw [heq]
  refine isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_iInter fun r => isClosed_iInter fun _ => ?_
  exact isClosed_le (MDifferentiable.continuous hf).norm continuous_const

lemma mapsTo_hull (n : ℕ) {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin n → ℂ) M] [ChartedSpace (Fin n → ℂ) N]
    {f : M → N} (hf : MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ (Fin n → ℂ)) f)
    {L : Set M} {K : Set N} (h : MapsTo f L K) :
    MapsTo f (hull n L) (hull n K) := by
  intro x hx g hg r hr
  exact hx (g ∘ f) (MDifferentiable.comp hg hf) r (fun y hy => hr (f y) (h hy))

lemma mdiff_open_val (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (U : Opens X) :
    MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ (Fin n → ℂ)) (Subtype.val : ↥U → X) := by
  first
  | exact (contMDiff_subtypeVal (I := modelWithCornersSelf ℂ (Fin n → ℂ))
      (n := 1) (U := U)).mdifferentiable (by simp)
  | exact (contMDiff_subtype_val (I := modelWithCornersSelf ℂ (Fin n → ℂ))
      (n := 1) (U := U)).mdifferentiable (by simp)

lemma mdiff_open_inclusion (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {V A : Opens X} (h : V ≤ A) :
    MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
      (modelWithCornersSelf ℂ (Fin n → ℂ)) (Opens.inclusion h) :=
  (contMDiff_inclusion (I := modelWithCornersSelf ℂ (Fin n → ℂ))
    (n := 1) h).mdifferentiable (by simp)

lemma open_separates {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (hX : IsStein (n := n) X) (V : Opens X) :
    ({f : ↥V → ℂ | Holomorphic n f} : Set (↥V → ℂ)).SeparatesPoints := by
  intro x y hxy
  have hne : (x : X) ≠ (y : X) := fun he => hxy (Subtype.ext he)
  obtain ⟨f, hf, hsep⟩ := ((stein_iff n X).mp hX).1 hne
  have hf' : Holomorphic n f := hf
  exact ⟨f ∘ (Subtype.val : ↥V → X),
    MDifferentiable.comp hf' (mdiff_open_val n V), hsep⟩

lemma compact_preimage_open {X : Type*} [TopologicalSpace X] {A : Opens X}
    {C : Set X} (hC : IsCompact C) (hCA : C ⊆ (A : Set X)) :
    IsCompact ((Subtype.val : ↥A → X) ⁻¹' C) :=
  A.isOpenEmbedding'.isInducing.isCompact_preimage' hC
    (fun x hx => ⟨⟨x, hCA hx⟩, rfl⟩)

set_option maxHeartbeats 1500000 in
lemma exists_stein_of_compact_hull {n : ℕ} {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [ChartedSpace (Fin n → ℂ) X]
    (hX : IsStein (n := n) X) {A : Opens X} (L : Set ↥A)
    (hL : IsCompact (hull n L)) {O : Set X} (hO : IsOpen O)
    (hLO : hull n L ⊆ (Subtype.val : ↥A → X) ⁻¹' O) :
    ∃ V : Opens X, (Subtype.val : ↥A → X) '' L ⊆ (V : Set X) ∧
      IsStein (n := n) ↥V ∧ (V : Set X) ⊆ O := by
  classical
  letI : LocallyCompactSpace ↥A := A.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨C, hC, hLC, hCO⟩ :=
    exists_compact_between hL (hO.preimage continuous_subtype_val) hLO
  let B : Set ↥A := C \ interior C
  have hseparate (x : ↥B) : ∃ (f : ↥A → ℂ) (r : ℝ),
      Holomorphic n f ∧ (∀ y ∈ L, ‖f y‖ < r) ∧ r < ‖f x.1‖ := by
    have hxB : x.1 ∈ C \ interior C := x.property
    have hxHull : x.1 ∉ hull n L := fun h => hxB.2 (hLC h)
    have hw : ∃ (f : ↥A → ℂ) (r : ℝ),
        Holomorphic n f ∧ (∀ y ∈ L, ‖f y‖ ≤ r) ∧ r < ‖f x.1‖ := by
      by_contra hn
      apply hxHull
      intro f hf r hr
      exact le_of_not_gt (fun h => hn ⟨f, r, hf, hr, h⟩)
    obtain ⟨f, r, hf, hr, hx⟩ := hw
    obtain ⟨s, hrs, hsx⟩ := exists_between hx
    exact ⟨f, s, hf, fun y hy => (hr y hy).trans_lt hrs, hsx⟩
  choose f r hf hr hx using hseparate
  have hfc (j : ↥B) : Continuous (f j) := MDifferentiable.continuous (hf j)
  let E (j : ↥B) : Set ↥A := {y | r j < ‖f j y‖}
  have hcover : B ⊆ ⋃ j, E j := by
    intro x hxB
    exact mem_iUnion.mpr ⟨⟨x, hxB⟩, hx ⟨x, hxB⟩⟩
  obtain ⟨t, ht⟩ := (hC.diff isOpen_interior).elim_finite_subcover E
    (fun j => isOpen_lt continuous_const (hfc j).norm) hcover
  let P : Set ↥A := interior C ∩ (⋂ j : ↥t, {x : ↥A | ‖f j.1 x‖ < r j.1})
  have hP : IsOpen P :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun j : ↥t =>
      isOpen_lt (hfc j.1).norm continuous_const)
  let V : Opens X :=
    ⟨(Subtype.val : ↥A → X) '' P, A.isOpenEmbedding'.isOpenMap P hP⟩
  have hVA : V ≤ A := by
    change (Subtype.val : ↥A → X) '' P ⊆ (A : Set X)
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  let e : ↥V → ↥A := Opens.inclusion hVA
  have heP (x : ↥V) : e x ∈ P := by
    have hxV : x.1 ∈ (Subtype.val : ↥A → X) '' P := x.property
    obtain ⟨y, hy, he⟩ := hxV
    have hey : y = e x := Subtype.ext he
    exact hey ▸ hy
  refine ⟨V, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    have hyP : y ∈ P :=
      ⟨hLC (subset_hull n L hy), mem_iInter.mpr fun j => hr j.1 y hy⟩
    exact ⟨y, hyP, rfl⟩
  · refine (stein_iff n (↥V)).mpr ⟨open_separates hX V, ?_⟩
    intro S hS
    have he : MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
        (modelWithCornersSelf ℂ (Fin n → ℂ)) e := mdiff_open_inclusion n hVA
    have hbnd (j : ↥t) : ∃ b : ℝ, b < r j.1 ∧ ∀ y ∈ S, ‖f j.1 (e y)‖ ≤ b := by
      by_cases hne : S.Nonempty
      · have hc : Continuous (fun y : ↥V => ‖f j.1 (e y)‖) :=
          ((hfc j.1).comp he.continuous).norm
        obtain ⟨y, hy, hmax⟩ := hS.exists_isMaxOn hne hc.continuousOn
        exact ⟨‖f j.1 (e y)‖, mem_iInter.mp (heP y).2 j, isMaxOn_iff.mp hmax⟩
      · obtain ⟨b, hb⟩ := exists_lt (r j.1)
        exact ⟨b, hb, fun y hy => (hne ⟨y, hy⟩).elim⟩
    choose b hb hbS using hbnd
    let D : Set ↥A := C ∩ (⋂ j : ↥t, {x : ↥A | ‖f j.1 x‖ ≤ b j})
    have hD : IsCompact D :=
      hC.inter_right (isClosed_iInter fun j : ↥t =>
        isClosed_le (hfc j.1).norm continuous_const)
    have hDP : D ⊆ P := by
      intro x hxD
      have hbound (j : ↥t) : ‖f j.1 x‖ ≤ b j := mem_iInter.mp hxD.2 j
      have hxC : x ∈ interior C := by
        by_contra hn
        obtain ⟨j, hj⟩ := mem_iUnion.mp (ht ⟨hxD.1, hn⟩)
        obtain ⟨hjt, hxj⟩ := mem_iUnion.mp hj
        exact (not_lt_of_ge ((hbound ⟨j, hjt⟩).trans (hb ⟨j, hjt⟩).le)) hxj
      exact ⟨hxC, mem_iInter.mpr fun j => (hbound j).trans_lt (hb j)⟩
    have hDrange : D ⊆ Set.range e := by
      intro x hxD
      refine ⟨⟨(x : X), ⟨x, hDP hxD, rfl⟩⟩, ?_⟩
      exact Subtype.ext rfl
    have hDe : IsCompact (e ⁻¹' D) :=
      (Opens.isOpenEmbedding_of_le hVA).isInducing.isCompact_preimage' hD hDrange
    refine hDe.of_isClosed_subset (isClosed_hull n S) ?_
    intro x hxs
    change e x ∈ D
    refine ⟨interior_subset (heP x).1, mem_iInter.mpr ?_⟩
    intro j
    exact hxs (f j.1 ∘ e) (MDifferentiable.comp (hf j.1) he) (b j) (hbS j)
  · rintro x ⟨y, hy, rfl⟩
    exact hCO (interior_subset hy.1)

set_option maxHeartbeats 1500000 in
lemma family_to_basis {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [ChartedSpace (Fin n → ℂ) X]
    (hX : IsStein (n := n) X) {K : Set X} (hK : IsCompact K)
    (h : ∃ U : Set (Opens X), (∀ W ∈ U, IsStein (n := n) ↥W) ∧
      K = ⋂ W ∈ U, (W : Set X)) :
    (nhdsSet K).HasBasis
      (fun V : Opens X => K ⊆ (V : Set X) ∧ IsStein (n := n) ↥V)
      (fun V => (V : Set X)) := by
  classical
  obtain ⟨U, hU, hKU⟩ := h
  refine ⟨fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨O, hO, hKO, hOs⟩ := mem_nhdsSet_iff_exists.mp hs
    let W : ↥U → Opens X := fun j => j.1
    let H (j : ↥U) : Set X :=
      (Subtype.val : ↥(W j) → X) ''
        hull n ((Subtype.val : ↥(W j) → X) ⁻¹' K)
    have hKW (j : ↥U) : K ⊆ (W j : Set X) := by
      intro x hx
      rw [hKU] at hx
      exact mem_iInter.mp (mem_iInter.mp hx (W j)) j.property
    have hHW (j : ↥U) : H j ⊆ (W j : Set X) := by
      rintro x ⟨y, hy, rfl⟩
      exact y.property
    have hH (j : ↥U) : IsCompact (H j) := by
      have hKj := compact_preimage_open hK (hKW j)
      exact (((stein_iff n (↥(W j))).mp (hU (W j) j.property)).2 _ hKj).image
        continuous_subtype_val
    let H₀ : Set X := hull n K
    have hH₀ : IsCompact H₀ := ((stein_iff n X).mp hX).2 K hK
    have hcover : H₀ \ O ⊆ ⋃ j : ↥U, (H j)ᶜ := by
      intro x hx
      apply mem_iUnion.mpr
      by_contra hn
      have hxK : x ∈ K := by
        rw [hKU]
        refine mem_iInter.mpr fun V => mem_iInter.mpr fun hVU => ?_
        let j : ↥U := ⟨V, hVU⟩
        have hxH : x ∈ H j := by
          by_contra hh
          exact hn ⟨j, hh⟩
        exact hHW j hxH
      exact hx.2 (hKO hxK)
    obtain ⟨t, ht⟩ := (hH₀.diff hO).elim_finite_subcover
      (fun j : ↥U => (H j)ᶜ) (fun j => (hH j).isClosed.isOpen_compl) hcover
    let A : Opens X :=
      ⟨⋂ j : ↥t, (W j.1 : Set X), isOpen_iInter_of_finite fun j => (W j.1).isOpen⟩
    have hAW (j : ↥t) : A ≤ W j.1 := by
      change (⋂ k : ↥t, (W k.1 : Set X)) ⊆ (W j.1 : Set X)
      intro x hx
      exact mem_iInter.mp hx j
    let F : Set X := H₀ ∩ (⋂ j : ↥t, H j.1)
    have hF : IsCompact F :=
      hH₀.inter_right (isClosed_iInter fun j : ↥t => (hH j.1).isClosed)
    have hFA : F ⊆ (A : Set X) := by
      intro x hx
      change x ∈ ⋂ j : ↥t, (W j.1 : Set X)
      exact mem_iInter.mpr fun j => hHW j.1 (mem_iInter.mp hx.2 j)
    have hFO : F ⊆ O := by
      intro x hx
      by_contra hxo
      obtain ⟨j, hj⟩ := mem_iUnion.mp (ht ⟨hx.1, hxo⟩)
      obtain ⟨hjt, hxj⟩ := mem_iUnion.mp hj
      exact hxj (mem_iInter.mp hx.2 ⟨j, hjt⟩)
    let L : Set ↥A := (Subtype.val : ↥A → X) ⁻¹' K
    have hLF : hull n L ⊆ (Subtype.val : ↥A → X) ⁻¹' F := by
      intro x hx
      change (x : X) ∈ F
      refine ⟨?_, mem_iInter.mpr ?_⟩
      · have hm : MapsTo (Subtype.val : ↥A → X) L K := fun _ hy => hy
        exact mapsTo_hull n (mdiff_open_val n A) hm hx
      · intro j
        let e : ↥A → ↥(W j.1) := Opens.inclusion (hAW j)
        have hm : MapsTo e L ((Subtype.val : ↥(W j.1) → X) ⁻¹' K) :=
          fun _ hy => hy
        exact ⟨e x, mapsTo_hull n (mdiff_open_inclusion n (hAW j)) hm hx, rfl⟩
    have hL : IsCompact (hull n L) :=
      (compact_preimage_open hF hFA).of_isClosed_subset (isClosed_hull n L) hLF
    have hLO : hull n L ⊆ (Subtype.val : ↥A → X) ⁻¹' O :=
      fun _ hx => hFO (hLF hx)
    obtain ⟨V, hLV, hV, hVO⟩ := exists_stein_of_compact_hull hX L hL hO hLO
    refine ⟨V, ⟨?_, hV⟩, hVO.trans hOs⟩
    intro x hx
    have hxA : x ∈ (⋂ j : ↥t, (W j.1 : Set X)) :=
      mem_iInter.mpr fun j => hKW j.1 hx
    exact hLV ⟨⟨x, hxA⟩, hx, rfl⟩
  · rintro ⟨V, ⟨hKV, _⟩, hVs⟩
    exact mem_nhdsSet_iff_exists.mpr ⟨(V : Set X), V.isOpen, hKV, hVs⟩

lemma compact_nhds_countable {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {K : Set X} (hK : IsCompact K) : (nhdsSet K).IsCountablyGenerated := by
  letI : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  letI : (uniformity X).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (uniformity X)
  exact (IsCompact.nhdsSet_basis_uniformity hB.toHasBasis hK).isCountablyGenerated

lemma basis_to_sequence {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℂ) X] {K : Set X} (hK : IsCompact K)
    (h : (nhdsSet K).HasBasis
      (fun V : Opens X => K ⊆ (V : Set X) ∧ IsStein (n := n) ↥V)
      (fun V => (V : Set X))) :
    ∃ V : ℕ+ → Opens X, Antitone V ∧ (∀ j, IsStein (n := n) ↥(V j)) ∧
      K = ⋂ j, (V j : Set X) := by
  classical
  letI : (nhdsSet K).IsCountablyGenerated := compact_nhds_countable hK
  obtain ⟨B, hB, hBasis⟩ := h.exists_antitone_subbasis
  let V : ℕ+ → Opens X := fun j => B j.natPred
  refine ⟨V, ?_, fun j => (hB j.natPred).2, ?_⟩
  · intro i j hij
    change (B j.natPred : Set X) ⊆ (B i.natPred : Set X)
    exact hBasis.antitone (PNat.natPred_monotone hij)
  · ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun j => (hB j.natPred).1 hx
    · intro hx
      by_contra hxK
      have hm : ({x} : Set X)ᶜ ∈ nhdsSet K :=
        compl_singleton_mem_nhdsSet_iff.mpr hxK
      obtain ⟨j, hj⟩ := hBasis.mem_iff.mp hm
      have hxj : x ∈ (V j.succPNat : Set X) := mem_iInter.mp hx j.succPNat
      have hxB : x ∈ (B j : Set X) := by
        simpa only [V, Nat.natPred_succPNat] using hxj
      exact (hj hxB) (by simp)

lemma sequence_to_family {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] {K : Set X}
    (h : ∃ V : ℕ+ → Opens X, Antitone V ∧ (∀ j, IsStein (n := n) ↥(V j)) ∧
      K = ⋂ j, (V j : Set X)) :
    ∃ U : Set (Opens X), (∀ W ∈ U, IsStein (n := n) ↥W) ∧
      K = ⋂ W ∈ U, (W : Set X) := by
  obtain ⟨V, _, hV, hKV⟩ := h
  refine ⟨Set.range V, ?_, ?_⟩
  · rintro W ⟨j, rfl⟩
    exact hV j
  · rw [hKV]
    ext x
    constructor
    · intro hx
      refine mem_iInter.mpr fun W => mem_iInter.mpr ?_
      rintro ⟨j, rfl⟩
      exact mem_iInter.mp hx j
    · intro hx
      exact mem_iInter.mpr fun j =>
        mem_iInter.mp (mem_iInter.mp hx (V j)) ⟨j, rfl⟩

end SteinNeighborhoods442036

open SteinNeighborhoods442036

theorem OMA.solution : type_of% @OMA.S_mo_442036.main := by
  intro n X instTop instT2 instSecond instChart instManifold hX K hK
  dsimp only
  letI : LocallyCompactSpace X := by
    first
    | exact ChartedSpace.locallyCompactSpace (Fin n → ℂ) X
    | exact Manifold.locallyCompact_of_finiteDimensional
        (modelWithCornersSelf ℂ (Fin n → ℂ))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact basis_to_sequence (n := n) hK
  · intro h
    exact family_to_basis hX hK (sequence_to_family (n := n) h)
  · exact sequence_to_family (n := n)
  · intro h
    exact basis_to_sequence (n := n) hK (family_to_basis hX hK h)
