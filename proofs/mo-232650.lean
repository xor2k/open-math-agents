import OMAStatements.S_mo_232650

open Set OMA.S_mo_232650

/-- A dense locally compact subspace of a Hausdorff space is open. -/
private theorem isOpen_of_dense_locallyCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : Dense s) [LocallyCompactSpace s] : IsOpen s := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : s)
  obtain ⟨V, hV, hVK⟩ := (mem_nhds_subtype s ⟨x, hx⟩ K).mp hKnhds
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
  have hsub : U ∩ s ⊆ Subtype.val '' K := by
    intro y hy
    exact ⟨⟨y, hy.2⟩, hVK (hUV hy.1), rfl⟩
  have hclosed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hUK : U ⊆ Subtype.val '' K :=
    (hs.open_subset_closure_inter hU).trans (closure_minimal hsub hclosed)
  exact mem_nhds_iff.mpr ⟨U, hUK.trans (Subtype.coe_image_subset s K), hU, hxU⟩

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have hDense : Dense S := by
    refine ((dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_fst (Y := ℂ))).mono ?_
    intro p hp
    exact Or.inl (by simpa using hp)
  have hNotOpen : ¬ IsOpen S := by
    intro hOpen
    have hcont : Continuous (fun z : ℂ => ((0 : ℂ), z)) := continuous_const.prodMk continuous_id
    have hpre : (fun z : ℂ => ((0 : ℂ), z)) ⁻¹' S = {0} := by
      ext z
      simp [S]
    exact not_isOpen_singleton (0 : ℂ) (hpre ▸ hOpen.preimage hcont)
  constructor
  · rintro ⟨U, Z, hU, hZ, hS⟩
    -- adapted from `quotientNonneg` in Hilbert17.hilbert_17th_problem_poly.R1.H2.R1.H1.lean
    have hZall : Z = univ := by
      have hclosure := closure_minimal (hS.symm ▸ inter_subset_right) hZ
      rw [hDense.closure_eq] at hclosure
      exact eq_univ_of_univ_subset hclosure
    apply hNotOpen
    rwa [hS, hZall, inter_univ]
  · intro hLC
    exact hNotOpen (isOpen_of_dense_locallyCompact hDense)
