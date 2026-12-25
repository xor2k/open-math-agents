import OMAStatements.S_mo_177114

open OMA.S_mo_177114

open Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_177114.main := by
  intro ι X _ _ d K hK hfin hsep
  have fwd : ∀ i j x y, (x, y) ∈ graph d i j → (y, x) ∈ graph d j i := by
    rintro i j x y ⟨h1, h2⟩
    have := d.symm i j x h1
    simp only at h2
    rw [h2] at this
    exact this
  have inG : ∀ i j, ∀ p ∈ closure (graph d i j), p.1 ∈ (d.e i j).source → p ∈ graph d i j := by
    intro i j p hp hs
    refine ⟨hs, ?_⟩
    by_contra hne
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation hne
    have hc : ContinuousAt (d.e i j) p.1 := (d.e i j).continuousAt hs
    have h1 : (d.e i j) ⁻¹' U ∈ 𝓝 p.1 := hc.preimage_mem_nhds (hU.mem_nhds hpU)
    have h2 : ((d.e i j) ⁻¹' U) ×ˢ V ∈ 𝓝 p := prod_mem_nhds h1 (hV.mem_nhds hpV)
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.mp hp _ h2
    have : d.e i j q.1 ∈ V := by rw [hq2.2]; exact hq1.2
    exact hUV.le_bot ⟨hq1.1, this⟩
  set B : ∀ i j, Set (X i × X j) := fun i j => closure (graph d i j) \ graph d i j with hB
  have Bclosed : ∀ i j, IsClosed (B i j) := by
    intro i j
    have : B i j = closure (graph d i j) ∩ (Prod.fst ⁻¹' (d.e i j).source)ᶜ := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 (inG i j p h1 h)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h2 h.1⟩
    rw [this]
    exact isClosed_closure.inter ((d.e i j).open_source.preimage continuous_fst).isClosed_compl
  have tube : ∀ i j, ∃ (U : Set (X i)) (V : Set (X j)), IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧
      K j ⊆ V ∧ U ×ˢ V ⊆ (B i j)ᶜ := by
    intro i j
    refine generalized_tube_lemma (hK i) (hK j) (Bclosed i j).isOpen_compl ?_
    rintro p ⟨h1, h2⟩ ⟨h3, h4⟩
    exact h4 (hsep i j p h3 h1 h2)
  choose U V hU hV hKU hKV hUV using tube
  set W : ∀ i, Set (X i) := fun i => ⋂ j ∈ (hfin i).toFinset, (U i j ∩ V j i) with hW
  have Wopen : ∀ i, IsOpen (W i) := fun i =>
    isOpen_biInter_finset fun j _ => (hU i j).inter (hV j i)
  have KW : ∀ i, K i ⊆ W i := fun i x hx =>
    mem_iInter₂.mpr fun j _ => ⟨hKU i j hx, hKV j i hx⟩
  let s : Setoid (Σ i, W i) :=
    { r := rel d W
      iseqv :=
        { refl := fun a => d.refl a.1 a.2
          symm := fun {a b} h => fwd _ _ _ _ h
          trans := fun {a b c} h1 h2 => by
            obtain ⟨p1, p2⟩ := h1
            obtain ⟨q1, q2⟩ := h2
            simp only at p1 p2 q1 q2
            rw [← p2] at q1 q2
            have := d.trans a.1 b.1 c.1 a.2 p1 q1
            exact ⟨this.1, this.2.trans q2⟩ } }
  have openmk : IsOpenMap (Quotient.mk s) := by
    intro O hO
    change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' O))
    rw [isOpen_sigma_iff]
    intro j
    have e : Sigma.mk j ⁻¹' (Quotient.mk s ⁻¹' (Quotient.mk s '' O))
        = ⋃ i, (fun y : W j => (y : X j)) ⁻¹'
            ((d.e j i).source ∩ (d.e j i) ⁻¹' (Subtype.val '' ((fun z : W i => (⟨i, z⟩ : Σ i, W i)) ⁻¹' O))) := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨⟨i, x⟩, hx, hq⟩
        have h : rel d W ⟨j, y⟩ ⟨i, x⟩ := s.symm (Quotient.exact hq)
        exact ⟨i, h.1, x, hx, h.2.symm⟩
      · rintro ⟨i, h1, x, hx, h2⟩
        refine ⟨⟨i, x⟩, hx, Quotient.sound (s.symm ?_)⟩
        exact ⟨h1, h2.symm⟩
    rw [e]
    refine isOpen_iUnion fun i => IsOpen.preimage continuous_subtype_val ?_
    refine (d.e j i).isOpen_inter_preimage ?_
    exact (Wopen i).isOpenMap_subtype_val _ (hO.preimage continuous_sigmaMk)
  have oq : IsOpenQuotientMap (Quotient.mk s) :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', openmk⟩
  refine ⟨W, s, fun i => ⟨Wopen i, KW i⟩, fun a b => Iff.rfl, ?_, ?_⟩
  · rw [t2Space_iff_of_isOpenQuotientMap oq]
    have e : {q : (Σ i, W i) × (Σ i, W i) | Quotient.mk s q.1 = Quotient.mk s q.2}
        = {q | rel d W q.1 q.2} := by
      ext q; exact ⟨Quotient.exact, fun h => Quotient.sound h⟩
    rw [e, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ hxy
    have notcl : ((x : X i), (y : X j)) ∉ closure (graph d i j) := by
      intro hc
      have ne : (graph d i j).Nonempty := closure_nonempty_iff.mp ⟨_, hc⟩
      obtain ⟨p, hp⟩ := ne
      have hj : j ∈ (hfin i).toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨p.1, hp.1⟩
      have hi : i ∈ (hfin j).toFinset := by
        rw [Set.Finite.mem_toFinset]; exact ⟨p.2, (fwd i j p.1 p.2 hp).1⟩
      have h1 := (mem_iInter₂.mp x.2 j hj).1
      have h2 := (mem_iInter₂.mp y.2 i hi).2
      exact hUV i j (mk_mem_prod h1 h2) ⟨hc, hxy⟩
    obtain ⟨O1, O2, hO1, hO2, hx, hy, hsub⟩ := isOpen_prod_iff.mp
      isClosed_closure.isOpen_compl (x : X i) (y : X j) notcl
    have m1 : (fun z : W i => (⟨i, z⟩ : Σ i, W i)) '' (Subtype.val ⁻¹' O1) ∈ 𝓝 (⟨i, x⟩ : Σ i, W i) :=
      IsOpen.mem_nhds (isOpenMap_sigmaMk _ (hO1.preimage continuous_subtype_val)) ⟨x, hx, rfl⟩
    have m2 : (fun z : W j => (⟨j, z⟩ : Σ i, W i)) '' (Subtype.val ⁻¹' O2) ∈ 𝓝 (⟨j, y⟩ : Σ i, W i) :=
      IsOpen.mem_nhds (isOpenMap_sigmaMk _ (hO2.preimage continuous_subtype_val)) ⟨y, hy, rfl⟩
    refine Filter.mem_of_superset (prod_mem_nhds m1 m2) ?_
    rintro ⟨a, b⟩ ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩ hr
    exact hsub (mk_mem_prod hx' hy') (subset_closure hr)
  · intro i
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quotient_mk'.comp continuous_sigmaMk) ?_ (openmk.comp isOpenMap_sigmaMk)
    intro x y h
    have h' : rel d W ⟨i, x⟩ ⟨i, y⟩ := Quotient.exact h
    have := h'.2
    simp only at this
    rw [(d.refl i x).2] at this
    exact Subtype.ext this
