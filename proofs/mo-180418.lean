import OMAStatements.S_mo_180418

open Subgroup

-- adapted from `coatom_map_quotient` in proofs/mo-360058.lean
private theorem coatom_map_quotient {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    {M : Subgroup G} (hM : IsCoatom M) (hNM : N ≤ M) :
    IsCoatom (M.map (QuotientGroup.mk' N)) := by
  let f := QuotientGroup.mk' N
  have hf := QuotientGroup.mk'_surjective N
  have hm : (M.map f).comap f = M :=
    comap_map_eq_self (by simpa [f] using hNM)
  refine ⟨?_, fun K hK => ?_⟩
  · intro he
    change M.map f = ⊤ at he
    rw [he, comap_top] at hm
    exact hM.ne_top hm.symm
  · have hk : M < K.comap f := by
      rw [← hm]
      exact (comap_lt_comap_of_surjective hf).mpr hK
    exact comap_injective hf ((hM.lt_iff.mp hk).trans (comap_top f).symm)

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ hEquiv
  obtain ⟨φ, hφ⟩ := hEquiv
  have hImage := coatom_map_quotient H.normalCore hH H.normalCore_le
  have hProductImage : IsCoatom ((H.map (QuotientGroup.mk' H.normalCore)).map φ.toMonoidHom) :=
    (OrderIso.isCoatom_iff φ.mapSubgroup _).mpr hImage
  rw [hφ] at hProductImage
  have hProduct := Subgroup.isCoatom_comap_of_surjective
    (QuotientGroup.mk'_surjective (H₁.prod H₂).normalCore) hProductImage
  rw [Subgroup.comap_map_eq_self
    (by simpa only [QuotientGroup.ker_mk'] using (H₁.prod H₂).normalCore_le)] at hProduct
  -- Enlarging the second factor gives an intermediate subgroup.
  have hLe : H₁.prod H₂ ≤ H₁.prod (⊤ : Subgroup G₂) :=
    prod_mono_right H₁ le_top
  rcases hProduct.le_iff.mp hLe with hTop | hEq
  · left
    apply top_unique
    intro x _
    have hx : (x, (1 : G₂)) ∈ H₁.prod (⊤ : Subgroup G₂) := by
      rw [hTop]
      exact mem_top _
    exact (mem_prod.mp hx).1
  · right
    apply top_unique
    intro y _
    have hy : ((1 : G₁), y) ∈ H₁.prod (⊤ : Subgroup G₂) :=
      mem_prod.mpr ⟨H₁.one_mem, mem_top _⟩
    rw [hEq] at hy
    exact (mem_prod.mp hy).2
