import OMAStatements.S_mo_372739

namespace OMA.S_mo_372739_proof

open Set Metric Topology
open OMA.S_mo_372739

private lemma finite_of_isCompact_of_forall_subset_isClosed
    {X : Type} [TopologicalSpace X] {K D : Set X}
    (hK : IsCompact K) (hDK : D ⊆ K) (hD : ∀ E ⊆ D, IsClosed E) : D.Finite := by
  have hD_comp : IsCompact D := hK.of_isClosed_subset (hD D Subset.rfl) hDK
  have hopen : ∀ x : D, IsOpen (D \ {(x : X)})ᶜ := fun x =>
    (hD (D \ {(x : X)}) sdiff_subset).isOpen_compl
  have hcov : D ⊆ ⋃ x : D, (D \ {(x : X)})ᶜ := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    simp
  obtain ⟨t, ht⟩ := hD_comp.elim_finite_subcover (fun x : D => (D \ {(x : X)})ᶜ) hopen hcov
  refine (t.finite_toSet.image (Subtype.val : D → X)).subset ?_
  intro y hy
  have hy' := ht hy
  simp only [mem_iUnion, mem_compl_iff, mem_sdiff, mem_singleton_iff, not_and, not_not] at hy'
  obtain ⟨x, hxt, hxy⟩ := hy'
  exact ⟨x, hxt, (hxy hy).symm⟩

private lemma cwComplex_to_compactCellDecomposition
    {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    CompactCellDecomposition X := by
  refine ⟨?_, RelCWComplex.cell (univ : Set X),
    RelCWComplex.map (C := (univ : Set X)),
    RelCWComplex.source_eq, RelCWComplex.continuousOn, RelCWComplex.continuousOn_symm,
    RelCWComplex.pairwiseDisjoint', ?_, ?_, ?_⟩
  · intro A hA
    refine (CWComplex.closed (univ : Set X) A (subset_univ A)).mpr ?_
    intro n j
    exact hA (RelCWComplex.closedCell (C := (univ : Set X)) n j)
      (RelCWComplex.isCompact_closedCell (C := (univ : Set X)))
  · simpa [RelCWComplex.openCell] using CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))
  · intro n i x hx
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
    have hmem : RelCWComplex.map (C := (univ : Set X)) n i x ∈
        RelCWComplex.cellFrontier (C := (univ : Set X)) n i := ⟨x, hx, rfl⟩
    have hmem' := hJ hmem
    simp only [mem_iUnion] at hmem' ⊢
    obtain ⟨m, hm, j, _, hj⟩ := hmem'
    exact ⟨m, hm, j, hj⟩
  · intro K hK
    let S : Set (Σ n, RelCWComplex.cell (univ : Set X) n) :=
      {p | (K ∩ (RelCWComplex.map (C := (univ : Set X)) p.1 p.2 '' ball 0 1)).Nonempty}
    let pick : S → X := fun p => p.2.some
    have hpick_mem : ∀ p : S, pick p ∈ K ∧
        pick p ∈ RelCWComplex.map (C := (univ : Set X)) p.1.1 p.1.2 '' ball 0 1 :=
      fun p => p.2.some_mem
    have hdisj := RelCWComplex.pairwiseDisjoint' (C := (univ : Set X))
    have hpick_inj : Function.Injective pick := by
      intro p q hpq
      apply Subtype.ext
      by_contra hne
      have hdis := hdisj (mem_univ p.1) (mem_univ q.1) hne
      have h1 := (hpick_mem p).2
      rw [hpq] at h1
      exact Set.disjoint_left.mp hdis h1 (hpick_mem q).2
    let D : Set X := range pick
    have hDK : D ⊆ K := by
      rintro _ ⟨p, rfl⟩
      exact (hpick_mem p).1
    have hD_closed : ∀ E ⊆ D, IsClosed E := by
      intro E hED
      refine (CWComplex.closed (univ : Set X) E (subset_univ E)).mpr ?_
      intro n j
      obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n j
      let T : Set (Σ m, RelCWComplex.cell (univ : Set X) m) :=
        {⟨n, j⟩} ∪ ⋃ m ∈ (Finset.range n : Set ℕ),
          (fun k => (⟨m, k⟩ : Σ m, RelCWComplex.cell (univ : Set X) m)) '' (J m : Set _)
      have hT_fin : T.Finite := by
        refine (finite_singleton _).union ?_
        refine (Finset.range n).finite_toSet.biUnion fun m _ => ?_
        exact (J m).finite_toSet.image _
      have hclosed_sub : RelCWComplex.closedCell (C := (univ : Set X)) n j ⊆
          ⋃ q ∈ T, RelCWComplex.map (C := (univ : Set X)) q.1 q.2 '' ball 0 1 := by
        intro x hx
        rcases hx with ⟨y, hy, rfl⟩
        rw [← ball_union_sphere] at hy
        rcases hy with hy | hy
        · exact mem_biUnion (x := (⟨n, j⟩ : Σ m, RelCWComplex.cell (univ : Set X) m))
            (Or.inl rfl) ⟨y, hy, rfl⟩
        · have hmem' := hJ ⟨y, hy, rfl⟩
          simp only [mem_iUnion] at hmem'
          obtain ⟨m, hm, k, hk, hxk⟩ := hmem'
          refine mem_biUnion (x := (⟨m, k⟩ : Σ m, RelCWComplex.cell (univ : Set X) m)) ?_ hxk
          refine Or.inr (mem_biUnion (Finset.mem_range.mpr hm) ⟨k, hk, rfl⟩)
      have hD_inter_fin : (D ∩ RelCWComplex.closedCell (C := (univ : Set X)) n j).Finite := by
        have hpre : (Subtype.val ⁻¹' T : Set S).Finite :=
          hT_fin.preimage Subtype.val_injective.injOn
        refine (hpre.image pick).subset ?_
        rintro _ ⟨⟨p, rfl⟩, hx⟩
        refine ⟨p, ?_, rfl⟩
        obtain ⟨q, hqT, hxq⟩ := mem_iUnion₂.mp (hclosed_sub hx)
        have hpq : p.1 = q := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj (mem_univ p.1) (mem_univ q) hne) (hpick_mem p).2 hxq
        simpa [hpq] using hqT
      exact (hD_inter_fin.subset (inter_subset_inter_left _ hED)).isClosed
    have hD_fin : D.Finite := finite_of_isCompact_of_forall_subset_isClosed hK hDK hD_closed
    have : Finite D := hD_fin.to_subtype
    have : Finite S := Finite.of_injective (fun p : S => (⟨pick p, ⟨p, rfl⟩⟩ : D)) (fun p q h =>
      hpick_inj (congrArg Subtype.val h))
    exact Set.toFinite S

private lemma compactCellDecomposition_to_cwComplex
    {X : Type} [TopologicalSpace X] [T2Space X] (h : CompactCellDecomposition X) :
    Nonempty (CWComplex (univ : Set X)) := by
  rcases h with ⟨hCT, I, f, hsrc, hcont, hsymm, hdisj, hunion, hbdr, hfin⟩
  refine ⟨CWComplex.mk I f hsrc hcont hsymm hdisj ?_ ?_ ?_⟩
  · intro n i
    have hK : IsCompact (f n i '' sphere 0 1) :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).image_of_continuousOn
        ((hcont n i).mono sphere_subset_closedBall)
    have hS : {p : Σ m, I m | ((f n i '' sphere 0 1) ∩ (f p.1 p.2 '' ball 0 1)).Nonempty}.Finite :=
      hfin _ hK
    have hSm : ∀ m, {j : I m |
        ((f n i '' sphere 0 1) ∩ (f m j '' ball 0 1)).Nonempty}.Finite := fun m =>
      hS.preimage (f := Sigma.mk m) (fun _ _ _ _ hab => by cases hab; rfl)
    refine ⟨fun m => (hSm m).toFinset, ?_⟩
    intro x hx
    have hmem := hbdr n i hx
    simp only [mem_iUnion] at hmem ⊢
    obtain ⟨m, hm, j, hj⟩ := hmem
    refine ⟨m, hm, j, ?_, image_mono ball_subset_closedBall hj⟩
    exact (hSm m).mem_toFinset.mpr ⟨f n i x, ⟨x, hx, rfl⟩, hj⟩
  · intro A _ hA
    apply hCT
    intro K hK
    let S := {p : Σ n, I n | (K ∩ (f p.1 p.2 '' ball 0 1)).Nonempty}
    have hS : S.Finite := hfin K hK
    have heq : A ∩ K = (⋃ p ∈ S, (A ∩ f p.1 p.2 '' closedBall 0 1)) ∩ K := by
      ext x
      constructor
      · rintro ⟨hxA, hxK⟩
        refine ⟨?_, hxK⟩
        have hxU : x ∈ ⋃ n, ⋃ i, f n i '' ball 0 1 := by
          rw [hunion]; exact mem_univ x
        simp only [mem_iUnion] at hxU
        obtain ⟨n, i, hxi⟩ := hxU
        exact mem_biUnion (x := (⟨n, i⟩ : Σ n, I n)) ⟨x, hxK, hxi⟩
          ⟨hxA, image_mono ball_subset_closedBall hxi⟩
      · rintro ⟨hxU, hxK⟩
        obtain ⟨p, _, hxA, _⟩ := mem_iUnion₂.mp hxU
        exact ⟨hxA, hxK⟩
    rw [heq]
    exact (hS.isClosed_biUnion fun p _ => hA p.1 p.2).inter hK.isClosed
  · refine Subset.antisymm (subset_univ _) ?_
    rw [← hunion]
    refine iUnion_mono fun n => iUnion_mono fun i => image_mono ball_subset_closedBall

private lemma triangulable_iff_compactTriangulation
    {X : Type} [TopologicalSpace X] [T2Space X] (hCT : CompactTest X) :
    Triangulable X ↔ CompactTriangulation X := by
  constructor
  · rintro ⟨V, c, hweak⟩
    refine ⟨V, c, fun K hK => ?_⟩
    let S : Set (Finset V) := (fun x => (c.coord x).support) '' K
    let pick : S → X := fun s => Classical.choose s.2
    have hpick : ∀ s : S, pick s ∈ K ∧ (c.coord (pick s)).support = s.1 :=
      fun s => Classical.choose_spec s.2
    have hpick_inj : Function.Injective pick := by
      intro s t hst
      apply Subtype.ext
      rw [← (hpick s).2, ← (hpick t).2, hst]
    let D : Set X := range pick
    have hDK : D ⊆ K := by
      rintro _ ⟨s, rfl⟩
      exact (hpick s).1
    have hD_closed : ∀ E ⊆ D, IsClosed E := by
      intro E hED
      apply hweak
      intro x
      have hD_inter_fin : (D ∩ {y | (c.coord y).support ⊆ (c.coord x).support}).Finite := by
        have hinj : InjOn (fun y => (c.coord y).support)
            (D ∩ {y | (c.coord y).support ⊆ (c.coord x).support}) := by
          rintro _ ⟨⟨s, rfl⟩, _⟩ _ ⟨⟨t, rfl⟩, _⟩ hst
          have hst' : s = t := Subtype.ext (by rw [← (hpick s).2, ← (hpick t).2]; exact hst)
          rw [hst']
        refine Set.Finite.of_finite_image ?_ hinj
        refine (c.coord x).support.powerset.finite_toSet.subset ?_
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact Finset.mem_powerset.mpr hy
      exact (hD_inter_fin.subset (inter_subset_inter_left _ hED)).isClosed
    have hD_fin : D.Finite := finite_of_isCompact_of_forall_subset_isClosed hK hDK hD_closed
    have : Finite D := hD_fin.to_subtype
    have : Finite S := Finite.of_injective (fun s : S => (⟨pick s, ⟨s, rfl⟩⟩ : D)) (fun s t h =>
      hpick_inj (congrArg Subtype.val h))
    exact Set.toFinite S
  · rintro ⟨V, c, hcomp⟩
    refine ⟨V, c, fun A hA => ?_⟩
    apply hCT
    intro K hK
    let S : Set (Finset V) := (fun x => (c.coord x).support) '' K
    have hS : S.Finite := hcomp K hK
    let rep : S → X := fun s => Classical.choose s.2
    have hrep : ∀ s : S, rep s ∈ K ∧ (c.coord (rep s)).support = s.1 :=
      fun s => Classical.choose_spec s.2
    have heq : A ∩ K = (⋃ s : S, A ∩ {y | (c.coord y).support ⊆ (c.coord (rep s)).support}) ∩ K := by
      ext y
      constructor
      · rintro ⟨hyA, hyK⟩
        refine ⟨?_, hyK⟩
        let s : S := ⟨(c.coord y).support, ⟨y, hyK, rfl⟩⟩
        refine mem_iUnion.mpr ⟨s, hyA, ?_⟩
        simp [(hrep s).2, s]
      · rintro ⟨hyU, hyK⟩
        obtain ⟨s, hyA, _⟩ := mem_iUnion.mp hyU
        exact ⟨hyA, hyK⟩
    rw [heq]
    have : Finite S := hS.to_subtype
    exact (isClosed_iUnion_of_finite fun s : S => hA (rep s)).inter hK.isClosed

end OMA.S_mo_372739_proof

theorem OMA.solution : type_of% @OMA.S_mo_372739.main := by
  intro X _ _
  have h1 : Nonempty (Topology.CWComplex (Set.univ : Set X)) ↔
      OMA.S_mo_372739.CompactCellDecomposition X :=
    ⟨fun ⟨_⟩ => OMA.S_mo_372739_proof.cwComplex_to_compactCellDecomposition,
      OMA.S_mo_372739_proof.compactCellDecomposition_to_cwComplex⟩
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨hcw, hnt⟩
    have hcd := h1.mp hcw
    exact ⟨hcd, fun hct => hnt ((OMA.S_mo_372739_proof.triangulable_iff_compactTriangulation hcd.1).mpr hct)⟩
  · rintro ⟨hcd, hnct⟩
    exact ⟨h1.mpr hcd, fun ht => hnct ((OMA.S_mo_372739_proof.triangulable_iff_compactTriangulation hcd.1).mp ht)⟩
