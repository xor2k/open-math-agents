import OMAStatements.S_arxiv_2610_34398

open CategoryTheory OMA.S_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective p).mp hp (h (1 : R))
  let lift : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have hlift : lift ≫ p = h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change p (LinearMap.toSpanSingleton R Y y 1) = h (1 : R)
    simpa only [LinearMap.toSpanSingleton_apply_one] using hy
  obtain ⟨v, hv⟩ := hg.2 Y hY lift
  exact ⟨v ≫ p, by rw [← Category.assoc, hv, hlift]⟩
