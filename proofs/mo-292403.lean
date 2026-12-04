import OMAStatements.S_mo_292403
open OMA.S_mo_292403
open Set TopologicalSpace AlgebraicGeometry

namespace OMA.Mo292403

abbrev ClopenAt {T : Type*} [TopologicalSpace T] (x : T) :=
  {s : Set T // IsClopen s ∧ x ∈ s}

lemma clopenAt_nonempty {T : Type*} [TopologicalSpace T] (x : T) :
    Nonempty (ClopenAt x) :=
  ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩

lemma clopenAt_directed {T : Type*} [TopologicalSpace T] (x : T) :
    Directed (fun s t : Set T => t ⊆ s) (fun i : ClopenAt x => i.1) := by
  intro i j
  exact ⟨⟨i.1 ∩ j.1, i.2.1.inter j.2.1, ⟨i.2.2, j.2.2⟩⟩,
    inter_subset_left, inter_subset_right⟩

lemma exists_disjoint_of_compact {T I : Type*} [TopologicalSpace T] [Nonempty I]
    {K : Set T} (hK : IsCompact K) (F : I → Set T)
    (hF : ∀ i, IsClosed (F i)) (hd : Directed (fun s t : Set T => t ⊆ s) F)
    (h : Disjoint K (⋂ i, F i)) :
    ∃ i, Disjoint K (F i) := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subfamily_closed F hF
    (disjoint_iff_inter_eq_empty.mp h)
  obtain ⟨i, hi⟩ := hd.finset_le s
  refine ⟨i, (disjoint_iff_inter_eq_empty.mpr hs).mono_right ?_⟩
  exact subset_iInter fun j => subset_iInter fun hj => hi j hj

lemma compact_open_between {T : Type*} [TopologicalSpace T] [PrespectralSpace T]
    {K V : Set T} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ W : Set T, IsOpen W ∧ IsCompact W ∧ K ⊆ W ∧ W ⊆ V := by
  classical
  have hn (x : K) : ∃ W : Set T, (IsOpen W ∧ IsCompact W) ∧ x.1 ∈ W ∧ W ⊆ V :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (hKV x.2) hV
  choose W hW hxW hWV using hn
  have hcover : K ⊆ ⋃ x, W x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W (fun x => (hW x).1) hcover
  refine ⟨⋃ x ∈ s, W x, isOpen_iUnion (fun x => isOpen_iUnion fun _ : x ∈ s => (hW x).1),
    ?_, hs, iUnion_subset fun x => iUnion_subset fun _ => hWV x⟩
  exact s.finite_toSet.isCompact_biUnion (fun x _ => (hW x).2)

lemma connectedComponent_eq_clopenAt {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [PrespectralSpace T] [QuasiSeparatedSpace T] (x : T) :
    connectedComponent x = ⋂ i : ClopenAt x, i.1 := by
  classical
  let Q : Set T := ⋂ i : ClopenAt x, i.1
  have hQ (i : ClopenAt x) : Q ⊆ i.1 := iInter_subset _ i
  have hxQ : x ∈ Q := mem_iInter.mpr fun i => i.2.2
  have hQc : IsClosed Q := isClosed_iInter fun i => i.2.1.isClosed
  refine Subset.antisymm (subset_iInter fun i => i.2.1.connectedComponent_subset i.2.2) ?_
  refine IsPreconnected.subset_connectedComponent ?_ hxQ
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hAB hd
  have hdis (y : T) (hy : y ∈ Q) (ha : y ∈ A) (hb : y ∈ B) : False := by
    have hm : y ∈ Q ∩ (A ∩ B) := ⟨hy, ha, hb⟩
    rwa [hd] at hm
  have hqa : Q ∩ A = Q ∩ Bᶜ := by
    ext y
    exact ⟨fun h => ⟨h.1, hdis y h.1 h.2⟩,
      fun h => ⟨h.1, (hAB h.1).resolve_right h.2⟩⟩
  have hqb : Q ∩ B = Q ∩ Aᶜ := by
    ext y
    exact ⟨fun h => ⟨h.1, fun ha => hdis y h.1 ha h.2⟩,
      fun h => ⟨h.1, (hAB h.1).resolve_left h.2⟩⟩
  have hca : IsCompact (Q ∩ A) := hqa.symm ▸ (hQc.inter hB.isClosed_compl).isCompact
  have hcb : IsCompact (Q ∩ B) := hqb.symm ▸ (hQc.inter hA.isClosed_compl).isCompact
  obtain ⟨P, hP, hPc, hAP, hPA⟩ := compact_open_between hca hA inter_subset_right
  obtain ⟨R, hR, hRc, hBR, hRB⟩ := compact_open_between hcb hB inter_subset_right
  have hPR : Q ⊆ P ∪ R := by
    intro y hy
    exact (hAB hy).imp (fun ha => hAP ⟨hy, ha⟩) (fun hb => hBR ⟨hy, hb⟩)
  let K := (P ∩ R) ∪ (P ∪ R)ᶜ
  have hK : IsCompact K :=
    (hPc.inter_of_isOpen hRc hP hR).union (hP.union hR).isClosed_compl.isCompact
  have hKQ : Disjoint K Q := by
    rw [Set.disjoint_left]
    intro y hy hyQ
    rcases hy with hy | hy
    · exact hdis y hyQ (hPA hy.1) (hRB hy.2)
    · exact hy (hPR hyQ)
  let : Nonempty (ClopenAt x) := clopenAt_nonempty x
  obtain ⟨W, hKW⟩ := exists_disjoint_of_compact hK (fun i : ClopenAt x => i.1)
    (fun i => i.2.1.isClosed) (clopenAt_directed x) hKQ
  have hWcover : W.1 ⊆ P ∪ R := by
    intro y hy
    by_contra hn
    exact Set.disjoint_left.mp hKW (Or.inr hn) hy
  have heq : W.1 ∩ P = W.1 ∩ Rᶜ := by
    ext y
    exact ⟨fun h => ⟨h.1, fun hr => Set.disjoint_left.mp hKW (Or.inl ⟨h.2, hr⟩) h.1⟩,
      fun h => ⟨h.1, (hWcover h.1).resolve_right h.2⟩⟩
  have hcl : IsClopen (W.1 ∩ P) :=
    ⟨heq.symm ▸ W.2.1.isClosed.inter hR.isClosed_compl, W.2.1.isOpen.inter hP⟩
  by_cases hx : x ∈ P
  · exact Or.inl fun y hy => hPA (hQ ⟨_, hcl, ⟨W.2.2, hx⟩⟩ hy).2
  · refine Or.inr fun y hy => hRB ((hWcover (hQ W hy)).resolve_left ?_)
    exact fun hp => hQ ⟨_, isClopen_compl_iff.mpr hcl, fun h => hx h.2⟩ hy ⟨hQ W hy, hp⟩

end OMA.Mo292403

open OMA.Mo292403

theorem OMA.solution : type_of% @OMA.S_mo_292403.main := by
  classical
  intro X _ _ U Z hU hZ hZU h
  obtain ⟨x, hx, hcomp⟩ := h
  let f : ↥(U : Set X) → X := Subtype.val
  have hf : Topology.IsOpenEmbedding f := U.isOpen.isOpenEmbedding_subtypeVal
  let : CompactSpace (U : Set X) := isCompact_iff_compactSpace.mp hU.isCompact
  let : QuasiSeparatedSpace (U : Set X) := hf.quasiSeparatedSpace
  let : PrespectralSpace (U : Set X) := hf.prespectralSpace
  let xu : (U : Set X) := ⟨x, hx⟩
  let : Nonempty (ClopenAt xu) := clopenAt_nonempty xu
  have hQ : f '' (⋂ i : ClopenAt xu, i.1) = Z := by
    rw [← connectedComponent_eq_clopenAt xu]
    exact (connectedComponentIn_eq_image hx).symm.trans hcomp
  let F (i : ClopenAt xu) := closure (f '' i.1)
  have hF : Directed (fun s t : Set X => t ⊆ s) F := by
    intro i j
    obtain ⟨k, hki, hkj⟩ := clopenAt_directed xu i j
    exact ⟨k, closure_mono (image_mono hki), closure_mono (image_mono hkj)⟩
  have hdis : Disjoint (U : Set X)ᶜ (⋂ i, F i) := by
    rw [Set.disjoint_left]
    intro y hy hyF
    have hyZ : y ∈ Zᶜ := fun h => hy (hZU h)
    obtain ⟨V, hV, hyV, hVZ⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hyZ hZ.isOpen_compl
    have hcap : IsCompact (f ⁻¹' V) := by
      apply hf.isEmbedding.isCompact_iff.mpr
      rw [image_preimage_eq_inter_range]
      change IsCompact (V ∩ range (Subtype.val : ↥(U : Set X) → X))
      rw [Subtype.range_val]
      exact hV.2.inter_of_isOpen hU.isCompact hV.1 U.isOpen
    have hVQ : Disjoint (f ⁻¹' V) (⋂ i : ClopenAt xu, i.1) := by
      rw [Set.disjoint_left]
      intro z hz hzQ
      have hzZ : f z ∈ Z := hQ ▸ mem_image_of_mem f hzQ
      exact hVZ hz hzZ
    obtain ⟨i, hi⟩ := exists_disjoint_of_compact hcap (fun i : ClopenAt xu => i.1)
      (fun i => i.2.1.isClosed) (clopenAt_directed xu) hVQ
    have hyi : y ∈ closure (f '' i.1) := mem_iInter.mp hyF i
    obtain ⟨w, hwV, z, hzI, rfl⟩ := mem_closure_iff.mp hyi V hV.1 hyV
    exact Set.disjoint_left.mp hi hwV hzI
  obtain ⟨i, hi⟩ := exists_disjoint_of_compact U.isOpen.isClosed_compl.isCompact F
    (fun _ => isClosed_closure) hF hdis
  have hWc : IsClosed (f '' i.1) := by
    apply isClosed_of_closure_subset
    intro y hy
    have hyU : y ∈ (U : Set X) := by
      by_contra hn
      exact Set.disjoint_left.mp hi hn hy
    have hc : (⟨y, hyU⟩ : (U : Set X)) ∈ closure i.1 := closure_subtype.mpr hy
    rw [i.2.1.isClosed.closure_eq] at hc
    exact ⟨_, hc, rfl⟩
  have hW : IsClopen (f '' i.1) := ⟨hWc, hf.isOpenMap _ i.2.1.isOpen⟩
  have hxW : x ∈ f '' i.1 := ⟨xu, i.2.2, rfl⟩
  have hCU : connectedComponent x ⊆ (U : Set X) :=
    (hW.connectedComponent_subset hxW).trans (by rintro _ ⟨p, _, rfl⟩; exact p.2)
  have hcx : x ∈ connectedComponentIn (U : Set X) x := by
    rw [connectedComponentIn_eq_image hx]
    exact ⟨xu, mem_connectedComponent, rfl⟩
  refine ⟨x, ?_⟩
  rw [← hcomp]
  exact Subset.antisymm
    (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hCU)
    (isPreconnected_connectedComponentIn.subset_connectedComponent hcx)
