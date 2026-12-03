import OMAStatements.S_mo_474055

open Set

namespace Mo474055

private theorem main_proof : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR_closed, _, f, hf_surj, hf_le⟩
    let D : Set X := {x : X | R x x}
    have hD_closed : IsClosed D :=
      hR_closed.preimage (continuous_id.prodMk continuous_id)
    have hD_compact : CompactSpace {x : X // R x x} :=
      isCompact_iff_compactSpace.mp hD_closed.isCompact
    let _ : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    have hf_cont : Continuous f := continuous_coinduced_rng
    have hf_closedMap : IsClosedMap f := by
      intro F hF
      rw [isClosed_coinduced]
      have h_eq : f ⁻¹' (f '' F) =
          Prod.snd '' ((F ×ˢ univ) ∩ {xy : D × D | R xy.1.1 xy.2.1 ∧ R xy.2.1 xy.1.1}) := by
        ext y
        constructor
        · rintro ⟨x, hxF, hfx⟩
          refine ⟨(x, y), ⟨⟨hxF, trivial⟩, (hf_le x y).2 hfx.le, (hf_le y x).2 hfx.symm.le⟩,
            rfl⟩
        · rintro ⟨⟨x, y'⟩, ⟨⟨hxF, _⟩, h1, h2⟩, rfl⟩
          exact ⟨x, hxF, le_antisymm ((hf_le x y').1 h1) ((hf_le y' x).1 h2)⟩
      rw [h_eq]
      refine isClosedMap_snd_of_compactSpace _ ?_
      refine (hF.prod isClosed_univ).inter ?_
      have h1 : IsClosed {xy : D × D | R xy.1.1 xy.2.1} :=
        hR_closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
      have h2 : IsClosed {xy : D × D | R xy.2.1 xy.1.1} :=
        hR_closed.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
      exact h1.inter h2
    have : T2Space P := by
      refine ⟨fun {p q} hpq => ?_⟩
      obtain ⟨x₀, rfl⟩ := hf_surj p
      obtain ⟨y₀, rfl⟩ := hf_surj q
      have h_fiber : ∀ z : D, IsClosed (f ⁻¹' {f z}) := by
        intro z
        have h_eq : f ⁻¹' {f z} = {w : D | R z.1 w.1 ∧ R w.1 z.1} := by
          ext w
          simp only [mem_preimage, mem_singleton_iff]
          constructor
          · intro h
            exact ⟨(hf_le z w).2 h.symm.le, (hf_le w z).2 h.le⟩
          · rintro ⟨h1, h2⟩
            exact le_antisymm ((hf_le w z).1 h2) ((hf_le z w).1 h1)
        rw [h_eq]
        have h1 : IsClosed {w : D | R z.1 w.1} :=
          hR_closed.preimage (continuous_const.prodMk continuous_subtype_val)
        have h2 : IsClosed {w : D | R w.1 z.1} :=
          hR_closed.preimage (continuous_subtype_val.prodMk continuous_const)
        exact h1.inter h2
      have h_disj : Disjoint (f ⁻¹' {f x₀}) (f ⁻¹' {f y₀}) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        ext w
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact hpq (h1.symm.trans h2)
      obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hUV⟩ :=
        normal_separation (h_fiber x₀) (h_fiber y₀) h_disj
      refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ,
        (hf_closedMap _ hU_open.isClosed_compl).isOpen_compl,
        (hf_closedMap _ hV_open.isClosed_compl).isOpen_compl,
        ?_, ?_, ?_⟩
      · rintro ⟨w, hwU, hfw⟩
        exact hwU (hxU hfw)
      · rintro ⟨w, hwV, hfw⟩
        exact hwV (hyV hfw)
      · rw [Set.disjoint_iff_inter_eq_empty]
        ext z
        simp only [mem_inter_iff, mem_compl_iff, mem_image, not_exists, not_and,
          mem_empty_iff_false, iff_false]
        intro h1 h2
        obtain ⟨w, rfl⟩ := hf_surj z
        have hwU : w ∈ U := by_contra fun hw => h1 w hw rfl
        have hwV : w ∈ V := by_contra fun hw => h2 w hw rfl
        exact Set.disjoint_left.mp hUV hwU hwV
    have h_order_closed : IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
      have h_eq : {uv : P × P | uv.1 ≤ uv.2} =
          Prod.map f f '' {xy : D × D | R xy.1.1 xy.2.1} := by
        ext ⟨u, v⟩
        simp only [mem_ofPred_eq, mem_image, Prod.ext_iff]
        constructor
        · intro huv
          obtain ⟨x, rfl⟩ := hf_surj u
          obtain ⟨y, rfl⟩ := hf_surj v
          exact ⟨(x, y), (hf_le x y).2 huv, rfl, rfl⟩
        · rintro ⟨⟨x, y⟩, hxy, rfl, rfl⟩
          exact (hf_le x y).1 hxy
      rw [h_eq]
      have h_sub_closed : IsClosed {xy : D × D | R xy.1.1 xy.2.1} :=
        hR_closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
      have : CompactSpace D := isCompact_iff_compactSpace.mp hD_closed.isCompact
      exact (h_sub_closed.isCompact.image (hf_cont.prodMap hf_cont)).isClosed
    exact ⟨D, inferInstance, hD_closed, inferInstance, h_order_closed, f, hf_cont, hf_surj⟩
  · rintro ⟨D, t, hD_closed, _, h_order_closed, f, hf_cont, hf_surj⟩
    let _ := t
    let R : X → X → Prop := fun x y => ∃ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    refine ⟨R, ?_, ?_, ?_⟩
    · have h_eq : {xy : X × X | R xy.1 xy.2} =
          Prod.map Subtype.val Subtype.val '' {xy : D × D | f xy.1 ≤ f xy.2} := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_image, Prod.map_apply, Prod.ext_iff, Prod.exists,
          Subtype.exists, R]
        constructor
        · rintro ⟨hx, hy, hle⟩
          exact ⟨x, hx, y, hy, hle, rfl, rfl⟩
        · rintro ⟨x', hx', y', hy', hle, rfl, rfl⟩
          exact ⟨hx', hy', hle⟩
      rw [h_eq]
      have : CompactSpace D := isCompact_iff_compactSpace.mp hD_closed.isCompact
      have h_sub_closed : IsClosed {xy : D × D | f xy.1 ≤ f xy.2} :=
        h_order_closed.preimage (hf_cont.prodMap hf_cont)
      exact (h_sub_closed.isCompact.image
        (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
    · rintro x y z ⟨hx, hy, hxy⟩ ⟨hy', hz, hyz⟩
      exact ⟨hx, hz, hxy.trans hyz⟩
    · refine ⟨fun x => f ⟨x.1, x.2.choose⟩, ?_, ?_⟩
      · intro p
        obtain ⟨⟨x, hx⟩, rfl⟩ := hf_surj p
        exact ⟨⟨x, hx, hx, le_rfl⟩, rfl⟩
      · intro x y
        constructor
        · rintro ⟨hx, hy, hxy⟩
          exact hxy
        · intro hxy
          exact ⟨x.2.choose, y.2.choose, hxy⟩

end Mo474055

theorem OMA.solution : type_of% @OMA.S_mo_474055.main :=
  Mo474055.main_proof
