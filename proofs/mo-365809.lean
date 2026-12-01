import OMAStatements.S_mo_365809

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  constructor
  · intro A B _ _ f b
    refine ⟨Monoid.Coprod.lift f (zpowersHom B b), ⟨by simp, by simp⟩, ?_⟩
    rintro g ⟨hf, hb⟩
    -- adapted from `bs_ext` in proofs/Green100.green_100.variants.helfgott_juschenko.lean
    apply Monoid.Coprod.hom_ext
    · simpa only [Monoid.Coprod.lift_comp_inl] using hf
    · apply MonoidHom.ext_mint
      simpa using hb
  · intro R A B _ _ _ _ _ f b
    refine ⟨f.coprod (LinearMap.toSpanSingleton R B b), ⟨by simp, by simp⟩, ?_⟩
    rintro g ⟨hf, hb⟩
    -- adapted from `Ψ_map` in proofs/mo-307777.lean
    apply LinearMap.prod_ext
    · simpa only [LinearMap.coprod_inl] using hf
    · apply LinearMap.ext_ring
      simpa [LinearMap.inr_apply] using hb
