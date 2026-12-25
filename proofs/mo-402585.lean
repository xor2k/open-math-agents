import OMAStatements.S_mo_402585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402585.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ hM
    refine ⟨?_, ?_, ?_⟩
    · intro N
      obtain ⟨C, hC⟩ := hM N
      exact ⟨C, ⟨(Submodule.quotientEquivOfIsCompl C N hC.symm).symm⟩⟩
    · intro Q
      obtain ⟨C, hC⟩ := hM Q
      exact ⟨C, ⟨Submodule.quotientEquivOfIsCompl Q C hC⟩⟩
    · intro U W hUW
      obtain ⟨C, hC⟩ := hM U
      have h : IsCompl (U.comap W.subtype) (C.comap W.subtype) := by
        constructor
        · rw [Submodule.disjoint_def]
          intro x hx hy
          exact Subtype.ext (Submodule.disjoint_def.mp hC.disjoint x.1 hx hy)
        · rw [codisjoint_iff, Submodule.eq_top_iff']
          intro x
          have hx : (x : M) ∈ U ⊔ C := by
            rw [hC.sup_eq_top]
            trivial
          obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp hx
          have hcW : c ∈ W := by
            have h1 : c = (x : M) - u := by
              rw [← huc]
              abel
            rw [h1]
            exact W.sub_mem x.2 (hUW hu)
          exact Submodule.mem_sup.mpr
            ⟨⟨u, hUW hu⟩, hu, ⟨c, hcW⟩, hc, Subtype.ext huc⟩
      exact ⟨(C.comap W.subtype).map W.subtype, hM _,
        ⟨(Submodule.quotientEquivOfIsCompl _ _ h).trans
          (Submodule.equivSubtypeMap W (C.comap W.subtype))⟩⟩
  · intro k W h
    have h1 := congrArg Multiset.sum h
    rw [Multiset.sum_map_sub] at h1
    simp only [Multiset.map_const', Multiset.sum_replicate, Multiset.map_id', nsmul_eq_mul] at h1
    linarith
  · intro k t W h
    unfold OMA.S_mo_402585.weightsSymmetric at h ⊢
    conv_rhs => rw [← h]
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro w _
    simp only [Function.comp_apply]
    ring
