import OMAStatements.S_mo_477164

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open OMA.S_mo_477164

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  constructor
  · intro T _ _ _ B C f
    constructor
    · rintro ⟨D, e, hf⟩
      have hf' : f = biprod.inl ≫ e.inv := by
        rw [← hf, Category.assoc, e.hom_inv_id, Category.comp_id]
      refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd,
        ?_, ?_, ?_⟩
      · simp [← Category.assoc, hf]
      · simp
      · apply eq_sub_of_add_eq
        rw [hf']
        calc
          _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
            rw [add_comm]
          _ = 𝟙 C := by simp
    · rintro ⟨r, D, i, p, hfr, hip, hpi⟩
      have hfp : f ≫ p = 0 := calc
        f ≫ p = f ≫ (p ≫ i) ≫ p := by rw [Category.assoc p i p, hip, Category.comp_id]
        _ = 0 := by
          rw [hpi]
          simp [Preadditive.sub_comp, Preadditive.comp_sub, ← Category.assoc, hfr]
      have hir : i ≫ r = 0 := calc
        i ≫ r = i ≫ (p ≫ i) ≫ r := by simp [← Category.assoc, hip]
        _ = 0 := by rw [hpi]; simp [Preadditive.sub_comp, hfr]
      -- adapted from `OMA.solution` in proofs/mo-328539.lean
      refine ⟨D, ⟨biprod.lift r p, biprod.desc f i, ?_, ?_⟩, ?_⟩
      · rw [biprod.lift_desc, hpi, add_sub_cancel]
      · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [hfr, hfp, hir, hip]
      · apply biprod.hom_ext <;> simp [hfr, hfp]
  · intro T _ _ _ _ _ _ t ht
    have zero_of_retraction (r : t.obj₂ ⟶ t.obj₁) (hr : t.mor₁ ≫ r = 𝟙 t.obj₁) :
        t.mor₃ = 0 := by
      calc
        t.mor₃ = t.mor₃ ≫ (shiftFunctor T (1 : ℤ)).map (t.mor₁ ≫ r) := by simp [hr]
        _ = 0 := by
          rw [Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ ht, zero_comp]
    have summand_of_zero (h : t.mor₃ = 0) : IsSummandInclusion t.mor₁ := by
      obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang t ht h
      exact ⟨t.obj₃, e, he⟩
    refine ⟨⟨?_, summand_of_zero⟩, ?_⟩
    · rintro ⟨D, e, he⟩
      exact zero_of_retraction (e.hom ≫ biprod.fst) (by simp [← Category.assoc, he])
    · intro n r hr hIso
      apply summand_of_zero
      exact zero_of_retraction (r ≫ inv (n • 𝟙 t.obj₁))
        (by rw [← Category.assoc, hr, IsIso.hom_inv_id])
