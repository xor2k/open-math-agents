import OMAStatements.S_mo_380417

theorem OMA.solution : type_of% @OMA.S_mo_380417.main := by
  intro G _ H hcomm C N
  have hHC : H ≤ C := fun _ hx =>
    Subgroup.mem_centralizer_iff.mpr fun y hy => hcomm y hy _ hx
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hC : (H.subgroupOf C).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hHC).mpr hCN
  have hN : (H.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  let f := Subgroup.inclusion hCN
  have hf : H.subgroupOf C ≤ (H.subgroupOf N).comap f := fun _ hx => hx
  refine ⟨hHC, hCN, hC, hN, hC, hN,
    QuotientGroup.map _ _ f hf, ?_⟩
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq, QuotientGroup.eq]
      exact fun h => h
