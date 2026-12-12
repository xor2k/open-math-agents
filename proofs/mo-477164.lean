import OMAStatements.S_mo_477164

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open OMA.S_mo_477164

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  constructor
  · intro T _ _ _ B C f
    constructor
    · rintro ⟨D, e, he⟩
      have hf : f = biprod.inl ≫ e.inv := by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
      refine ⟨e.hom ≫ biprod.fst, D, biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, ?_, ?_, ?_⟩
      · rw [← Category.assoc, he, biprod.inl_fst]
      · simp
      · rw [hf, eq_sub_iff_add_eq', Category.assoc, Category.assoc, ← Preadditive.comp_add,
          ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, biprod.total,
          Category.id_comp, e.hom_inv_id]
    · rintro ⟨r, D, i, p, hfr, hip, hpi⟩
      haveI : Mono f := mono_of_mono_fac hfr
      haveI : Mono i := mono_of_mono_fac hip
      have hfp : f ≫ p = 0 := by
        apply (cancel_mono i).1
        rw [Category.assoc, hpi, Preadditive.comp_sub, Category.comp_id,
          ← Category.assoc, hfr, Category.id_comp, sub_self, zero_comp]
      have hir : i ≫ r = 0 := by
        have hrf : r ≫ f = 𝟙 C - p ≫ i := by rw [hpi, sub_sub_cancel]
        apply (cancel_mono f).1
        rw [Category.assoc, hrf, Preadditive.comp_sub, Category.comp_id,
          ← Category.assoc, hip, Category.id_comp, sub_self, zero_comp]
      refine ⟨D, ⟨biprod.lift r p, biprod.desc f i, ?_, ?_⟩, ?_⟩
      · rw [biprod.lift_desc, hpi, add_sub_cancel]
      · refine biprod.ext_from_iff.mpr ⟨biprod.ext_to_iff.mpr ⟨?_, ?_⟩,
          biprod.ext_to_iff.mpr ⟨?_, ?_⟩⟩
        all_goals simp [hfr, hip, hfp, hir]
      · apply biprod.ext_to_iff.mpr
        simp [hfr, hfp]
  · intro T _ _ _ _ _ _ t ht
    have split : t.mor₃ = 0 → IsSummandInclusion t.mor₁ := by
      intro h
      obtain ⟨e, he, _⟩ := exists_iso_binaryBiproduct_of_distTriang t ht h
      exact ⟨t.obj₃, e, he⟩
    refine ⟨⟨?_, split⟩, ?_⟩
    · rintro ⟨D, e, he⟩
      exact t.mor₃_eq_zero_of_mono₁ ht (mono_of_mono_fac he)
    · intro n r hr hi
      exact split (t.mor₃_eq_zero_of_mono₁ ht (mono_of_mono_fac hr))
