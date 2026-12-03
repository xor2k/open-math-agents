import OMAStatements.S_mo_319180

open OMA.S_mo_319180

namespace OMA.Mo319180Proof

open Set Filter Topology

lemma openInSubtype {Z : Type} [TopologicalSpace Z] {V : Set Z} {D : Set V}
    (hD : IsOpen D) :
    ∃ O : Set Z, IsOpen O ∧ (Subtype.val : V → Z) ⁻¹' O = D := by
  have hind : Topology.IsInducing (Subtype.val : V → Z) := ⟨rfl⟩
  exact hind.isOpen_iff.mp hD

lemma clopenAvoid {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    {a : Z} {D : Set Z} (hD : IsClosed D) (hd : Disjoint D (connectedComponent a)) :
    ∃ A : Set Z, IsClopen A ∧ a ∈ A ∧ Disjoint D A := by
  classical
  let I := {A : Set Z // IsClopen A ∧ a ∈ A}
  have hd' : D ∩ (⋂ i : I, (i : Set Z)) = ∅ := by
    apply Set.disjoint_iff_inter_eq_empty.mp
    change Disjoint D (⋂ i : {A : Set Z // IsClopen A ∧ a ∈ A}, (i : Set Z))
    rw [← connectedComponent_eq_iInter_isClopen a]
    exact hd
  obtain ⟨s, hs⟩ := hD.isCompact.elim_finite_subfamily_closed
    (fun i : I => (i : Set Z)) (fun i => i.property.1.isClosed) hd'
  refine ⟨⋂ i ∈ s, (i : Set Z), ⟨?_, ?_⟩, ?_, Set.disjoint_iff_inter_eq_empty.mpr hs⟩
  · exact isClosed_iInter (fun i => isClosed_iInter (fun _ => i.property.1.isClosed))
  · exact isOpen_biInter_finset (fun i _ => i.property.1.isOpen)
  · exact mem_iInter₂.mpr (fun i _ => i.property.2)

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

lemma properPatchClosed (hf : Continuous f) (hsep : IsSeparatedMap f)
    {U : Set X} {V : Set Y} (h : MapsTo f U V)
    (hp : IsProperMap (Set.MapsTo.restrict f U V h))
    {z : X} (hzV : f z ∈ V) (hz : z ∈ closure U) : z ∈ U := by
  classical
  have hr : range (Subtype.val : U → X) = U := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · intro hw
      exact ⟨⟨w, hw⟩, rfl⟩
  have hm : MapClusterPt z (⊤ : Filter U) (Subtype.val : U → X) := by
    rw [MapClusterPt, Filter.map_top, hr]
    exact mem_closure_iff_clusterPt.mp hz
  obtain ⟨l, _, hl⟩ := mapClusterPt_iff_ultrafilter.mp hm
  let zV : V := ⟨f z, hzV⟩
  have hfl : Tendsto (Set.MapsTo.restrict f U V h) (↑l : Filter U) (nhds zV) := by
    apply tendsto_subtype_rng.mpr
    exact (hf.tendsto z).comp hl
  obtain ⟨u, heu, hlu⟩ := hp.ultrafilter_le_nhds_of_tendsto hfl
  have he : f (u : X) = f z := congrArg (fun v : V => (v : Y)) heu
  have hlu' : Tendsto (Subtype.val : U → X) (↑l : Filter U) (nhds (u : X)) :=
    (continuous_subtype_val.tendsto u).comp hlu
  by_contra hn
  have hne : (u : X) ≠ z := fun eq => hn (eq ▸ u.property)
  obtain ⟨P, Q, hP, hQ, huP, hzQ, hd⟩ := hsep (u : X) z he hne
  have hlP : (Subtype.val : U → X) ⁻¹' P ∈ (l : Filter U) :=
    Filter.mem_map.mp (hlu' (hP.mem_nhds huP))
  have hlQ : (Subtype.val : U → X) ⁻¹' Q ∈ (l : Filter U) :=
    Filter.mem_map.mp (hl (hQ.mem_nhds hzQ))
  obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (inter_mem hlP hlQ)
  exact (Set.disjoint_left.mp hd) hw.1 hw.2

lemma properPatchTarget {U T : Set X} {V : Set Y} {y : Y}
    (h : MapsTo f U V) (hp : IsProperMap (Set.MapsTo.restrict f U V h))
    (hT : IsOpen T) (hyV : V ∈ nhds y)
    (hcover : ∀ z ∈ U, f z = y → z ∈ T) :
    ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ V ∧
      ∀ z ∈ U, f z ∈ N → z ∈ T := by
  classical
  let g : U → V := Set.MapsTo.restrict f U V h
  let D : Set U := (Subtype.val : U → X) ⁻¹' Tᶜ
  have hD : IsClosed D := hT.isClosed_compl.preimage continuous_subtype_val
  have hclosed : IsClosed (g '' D) := hp.isClosedMap D hD
  let yV : V := ⟨y, mem_of_mem_nhds hyV⟩
  have hgood : yV ∈ (g '' D)ᶜ := by
    intro hm
    obtain ⟨u, hu, he⟩ := hm
    have hu' : (u : X) ∉ T := hu
    exact hu' (hcover (u : X) u.property (congrArg (fun v : V => (v : Y)) he))
  obtain ⟨O, hO, heq⟩ := openInSubtype hclosed.isOpen_compl
  have hyO : y ∈ O := by
    change yV ∈ (Subtype.val : V → Y) ⁻¹' O
    rw [heq]
    exact hgood
  refine ⟨O ∩ interior V, hO.inter isOpen_interior,
    ⟨hyO, mem_interior_iff_mem_nhds.mpr hyV⟩, ?_, ?_⟩
  · intro w hw
    exact interior_subset hw.2
  · intro z hz hzn
    by_contra hzT
    have hm : g ⟨z, hz⟩ ∈ (Subtype.val : V → Y) ⁻¹' O := hzn.1
    rw [heq] at hm
    exact hm ⟨⟨z, hz⟩, hzT, rfl⟩

set_option maxHeartbeats 1500000 in
lemma piClosedOfCompactFibres (hf : Continuous f) (hsep : IsSeparatedMap f)
    (hloc : LocallyUniversallyClosed f) (hcompact : ∀ y : Y, IsCompact (f ⁻¹' {y})) :
    PiClosed f := by
  classical
  intro C hC
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let F : Set X := f ⁻¹' {f x}
  have fx_eq (u : F) : f (u : X) = f x := u.property
  let a : F := ⟨x, by simp [F]⟩
  letI : CompactSpace F := isCompact_iff_compactSpace.mp (hcompact (f x))
  letI : T2Space F := by
    constructor
    intro b d hbd
    have hne : (b : X) ≠ (d : X) := fun he => hbd (Subtype.ext he)
    obtain ⟨P, Q, hP, hQ, hbP, hdQ, hd⟩ :=
      hsep (b : X) (d : X) ((fx_eq b).trans (fx_eq d).symm) hne
    refine ⟨(Subtype.val : F → X) ⁻¹' P, (Subtype.val : F → X) ⁻¹' Q,
      hP.preimage continuous_subtype_val, hQ.preimage continuous_subtype_val,
      hbP, hdQ, ?_⟩
    exact Set.disjoint_left.mpr (fun _ hwP hwQ => (Set.disjoint_left.mp hd) hwP hwQ)
  have havoid : Disjoint ((Subtype.val : F → X) ⁻¹' C) (connectedComponent a) := by
    refine Set.disjoint_left.mpr ?_
    intro b hbC hb
    have hab : a ∈ connectedComponent b := by
      rw [← connectedComponent_eq hb]
      exact mem_connectedComponent
    have heF : (f ⁻¹' {f (b : X)} : Set X) = F := by
      change f ⁻¹' {f (b : X)} = f ⁻¹' {f x}
      rw [fx_eq b]
    have hcomp : x ∈ connectedComponentIn (f ⁻¹' {f (b : X)}) (b : X) := by
      rw [heF, connectedComponentIn_eq_image (F := F) b.property]
      exact ⟨a, hab, rfl⟩
    exact hx ⟨(b : X), hbC, fx_eq b, hcomp⟩
  obtain ⟨A, hA, haA, hdA⟩ :=
    clopenAvoid (hC.preimage continuous_subtype_val) havoid
  obtain ⟨G, hG, hGA⟩ := openInSubtype hA.isOpen
  let W : Set X := G \ C
  have hW : IsOpen W := hG.sdiff hC
  have hWA (b : F) : (b : X) ∈ W ↔ b ∈ A := by
    have hgb : (b : X) ∈ G ↔ b ∈ A := by
      change b ∈ (Subtype.val : F → X) ⁻¹' G ↔ b ∈ A
      rw [hGA]
    constructor
    · intro hb
      exact hgb.mp hb.1
    · intro hb
      exact ⟨hgb.mpr hb, fun hc => (Set.disjoint_left.mp hdA) hc hb⟩
  let B : Set X := (Subtype.val : F → X) '' A
  have hB : IsCompact B := hA.isClosed.isCompact.image continuous_subtype_val
  have hxB : x ∈ B := ⟨a, haA, rfl⟩
  have hBW : B ⊆ W := by
    rintro _ ⟨b, hb, rfl⟩
    exact (hWA b).mpr hb
  have hWB (z : X) (hz : z ∈ W) (he : f z = f x) : z ∈ B := by
    let b : F := ⟨z, he⟩
    exact ⟨b, (hWA b).mp hz, rfl⟩
  have hex : ∀ i : B, ∃ (U : Set X) (V : Set Y) (h : MapsTo f U V),
      (i : X) ∈ interior U ∧ U ⊆ W ∧ V ∈ nhds (f x) ∧
        IsProperMap (Set.MapsTo.restrict f U V h) := by
    intro i
    obtain ⟨U, V, h, hi, hUW, hV, hp⟩ := hloc (i : X) W hW (hBW i.property)
    have he : f (i : X) = f x := by
      obtain ⟨b, _, hb⟩ := i.property
      rw [← hb]
      exact fx_eq b
    refine ⟨U, V, h, mem_interior_iff_mem_nhds.mpr hi, hUW, ?_, hp⟩
    rwa [← he]
  choose U V h hUi hUW hV hp using hex
  have hcover : B ⊆ ⋃ i : B, interior (U i) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hUi ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ :=
    hB.elim_finite_subcover (fun i : B => interior (U i)) (fun _ => isOpen_interior) hcover
  let T : Set X := ⋃ i ∈ s, interior (U i)
  let K : Set X := ⋃ i ∈ s, closure (U i)
  have hTo : IsOpen T := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_interior))
  have hKc : IsClosed K := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  have hTK : T ⊆ K := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i, hi, subset_closure (interior_subset hzi)⟩
  have hTW : T ⊆ W := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := mem_iUnion₂.mp hz
    exact hUW i (interior_subset hzi)
  have htargets : ∀ i : B, ∃ N : Set Y, IsOpen N ∧ f x ∈ N ∧ N ⊆ V i ∧
      ∀ z ∈ U i, f z ∈ N → z ∈ T := by
    intro i
    apply properPatchTarget (h i) (hp i) hTo (hV i)
    intro z hz he
    exact hs (hWB z (hUW i hz) he)
  choose N hNo hxN hNV hNt using htargets
  let L : Set Y := ⋂ i ∈ s, N i
  have hLo : IsOpen L := isOpen_biInter_finset (fun i _ => hNo i)
  have hxL : f x ∈ L := mem_iInter₂.mpr (fun i _ => hxN i)
  have hKT (z : X) (hz : z ∈ K) (hzL : f z ∈ L) : z ∈ T := by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    have hzNi : f z ∈ N i := mem_iInter₂.mp hzL i hi
    have hzUi : z ∈ U i := properPatchClosed hf hsep (h i) (hp i) (hNV i hzNi) hzi
    exact hNt i z hzUi hzNi
  refine Filter.mem_of_superset
    ((hTo.inter (hLo.preimage hf)).mem_nhds
      (show x ∈ T ∩ f ⁻¹' L from ⟨hs hxB, hxL⟩)) ?_
  intro z hz
  rintro ⟨c, hc, hcz, hzS⟩
  let S : Set X := connectedComponentIn (f ⁻¹' {f c}) c
  have hcS : c ∈ S := mem_connectedComponentIn (by simp)
  have hSL (w : X) (hw : w ∈ S) : f w ∈ L := by
    have he : f w = f c := connectedComponentIn_subset (f ⁻¹' {f c}) c hw
    rw [he, hcz]
    exact hz.2
  have hScover : S ⊆ T ∪ Kᶜ := by
    intro w hw
    by_cases hwK : w ∈ K
    · exact Or.inl (hKT w hwK (hSL w hw))
    · exact Or.inr hwK
  have hcK : c ∉ K := fun hmem => (hTW (hKT c hmem (hSL c hcS))).2 hc
  have hpre : IsPreconnected S := isPreconnected_connectedComponentIn
  obtain ⟨w, _, hwT, hwnK⟩ :=
    hpre T Kᶜ hTo hKc.isOpen_compl hScover ⟨z, hzS, hz.1⟩ ⟨c, hcS, hcK⟩
  exact hwnK (hTK hwT)

lemma locallyUniversallyClosedOfLocallyCompact [LocallyCompactSpace X] [T2Space Y]
    (hf : Continuous f) : LocallyUniversallyClosed f := by
  intro x W hW hx
  obtain ⟨K, hKn, hKW, hK⟩ := local_compact_nhds (hW.mem_nhds hx)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let h : MapsTo f K (univ : Set Y) := by
    intro z hz
    exact mem_univ _
  refine ⟨K, univ, h, hKn, hKW, Filter.univ_mem, ?_⟩
  have hg : Continuous (fun z : K => f (z : X)) := hf.comp continuous_subtype_val
  have hg' : Continuous (Set.MapsTo.restrict f K univ h) :=
    hg.subtype_mk (fun z => h z.property)
  exact hg'.isProperMap

end

lemma notPiClosedFst : ¬ PiClosed (Prod.fst : ℝ × ℝ → ℝ) := by
  intro hpi
  let C : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}
  have hprod : Continuous (fun p : ℝ × ℝ => p.1 * p.2) :=
    continuous_fst.mul continuous_snd
  have hC : IsClosed C :=
    isClosed_eq hprod (continuous_const : Continuous (fun _ : ℝ × ℝ => (1 : ℝ)))
  have hs : Sat (Prod.fst : ℝ × ℝ → ℝ) C =
      (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' ({0} : Set ℝ)ᶜ := by
    ext z
    constructor
    · rintro ⟨c, hc, he, _⟩
      change c.1 = z.1 at he
      change c.1 * c.2 = 1 at hc
      change z.1 ≠ 0
      intro hz
      have hc0 : c.1 = 0 := he.trans hz
      rw [hc0, zero_mul] at hc
      exact zero_ne_one hc
    · intro hz
      change z.1 ≠ 0 at hz
      let c : ℝ × ℝ := (z.1, z.1⁻¹)
      have hc : c ∈ C := by
        change z.1 * z.1⁻¹ = 1
        exact mul_inv_cancel₀ hz
      refine ⟨c, hc, rfl, ?_⟩
      let g : ℝ → ℝ × ℝ := fun t => (z.1, t)
      have hg : Continuous g := continuous_const.prodMk continuous_id
      have hcg : c ∈ range g := ⟨z.1⁻¹, rfl⟩
      have hzg : z ∈ range g := ⟨z.2, rfl⟩
      have hgsub : range g ⊆ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {c.1} := by
        rintro _ ⟨t, rfl⟩
        rfl
      exact ((isPreconnected_range hg).subset_connectedComponentIn hcg hgsub) hzg
  have hSopen : IsOpen (Sat (Prod.fst : ℝ × ℝ → ℝ) C) := by
    rw [hs]
    exact (isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl.preimage continuous_fst
  have hSnon : (Sat (Prod.fst : ℝ × ℝ → ℝ) C).Nonempty := by
    refine ⟨(1, 0), ?_⟩
    rw [hs]
    change (1 : ℝ) ≠ 0
    exact one_ne_zero
  have hSclopen : IsClopen (Sat (Prod.fst : ℝ × ℝ → ℝ) C) := ⟨hpi C hC, hSopen⟩
  have hzero : (0, 0) ∈ Sat (Prod.fst : ℝ × ℝ → ℝ) C := by
    rw [hSclopen.eq_univ hSnon]
    exact mem_univ _
  rw [hs] at hzero
  change (0 : ℝ) ≠ 0 at hzero
  exact hzero rfl

end OMA.Mo319180Proof

theorem OMA.solution : type_of% @OMA.S_mo_319180.main := by
  constructor
  · intro X Y _ _ f hf hsep hloc hcompact
    exact OMA.Mo319180Proof.piClosedOfCompactFibres hf hsep hloc hcompact
  · intro h
    apply OMA.Mo319180Proof.notPiClosedFst
    exact h (ℝ × ℝ) ℝ Prod.fst continuous_fst (T2Space.isSeparatedMap Prod.fst)
      (OMA.Mo319180Proof.locallyUniversallyClosedOfLocallyCompact continuous_fst)
