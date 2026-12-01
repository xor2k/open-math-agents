import OMAStatements.S_arxiv_2604_27615

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let F : J × Y → Y := fun p => flow (p.1.val, p.2)
  have hF : Continuous F :=
    hflow.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let bad : Set Y := Prod.snd '' (F ⁻¹' B)
  have hbad : IsClosed bad :=
    isClosedMap_snd_of_compactSpace _ (hB.isClosed.preimage hF)
  have hA_safe : A ⊆ badᶜ := by
    rintro y hy ⟨⟨t, z⟩, hz, rfl⟩
    exact (h t.val t.property).notMem_of_mem_left
      (mem_image_of_mem (fun x => flow (t.val, x)) hy) hz
  obtain ⟨δ, hδ, hthick⟩ := hA.exists_thickening_subset_open hbad.isOpen_compl hA_safe
  refine ⟨δ, hδ, ?_⟩
  intro A' _ hdist t ht
  apply Set.disjoint_left.mpr
  rintro _ ⟨y, hy, rfl⟩ hyB
  have hy_thick : y ∈ thickening δ A :=
    mem_thickening_iff_infEDist_lt.mpr ((infEDist_le_hausdorffEDist_of_mem hy).trans_lt hdist)
  exact (hthick hy_thick) ⟨(⟨t, ht⟩, y), hyB, rfl⟩
