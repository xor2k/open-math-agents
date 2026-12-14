import OMAStatements.S_mo_444845

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T X Y u v hu hv
    obtain ⟨f, hf⟩ := (hu Y).2 v
    obtain ⟨g, hg⟩ := (hv X).2 u
    change u ≫ ι.map f = v at hf
    change v ≫ ι.map g = u at hg
    have hfg : f ≫ g = 𝟙 X := by
      apply (hu X).1
      simp only [Functor.map_comp, ← Category.assoc, hf, hg, Functor.map_id, Category.comp_id]
    have hgf : g ≫ f = 𝟙 Y := by
      apply (hv Y).1
      simp only [Functor.map_comp, ← Category.assoc, hg, hf, Functor.map_id, Category.comp_id]
    exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩
  · intro C D _ _ ι _ _ X A
    simp only [Category.id_comp]
    exact ⟨ι.map_injective, ι.map_surjective⟩
  · intro C D _ _ L ι adj T A
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P j₁ j₂ hP X₁ X₂ Q k₁ k₂ hQ u₁ u₂ h₁ h₂
    obtain ⟨u, ⟨e₁, e₂⟩, _⟩ := hP (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    refine ⟨u, e₁, e₂, fun A => ?_⟩
    have r₁ (f : Q ⟶ A) : j₁ ≫ u ≫ ι.map f = u₁ ≫ ι.map (k₁ ≫ f) := by
      rw [← Category.assoc, e₁, Category.assoc, Functor.map_comp]
    have r₂ (f : Q ⟶ A) : j₂ ≫ u ≫ ι.map f = u₂ ≫ ι.map (k₂ ≫ f) := by
      rw [← Category.assoc, e₂, Category.assoc, Functor.map_comp]
    constructor
    · intro f g h
      change u ≫ ι.map f = u ≫ ι.map g at h
      refine (hQ (k₁ ≫ g) (k₂ ≫ g)).unique ?_ ⟨rfl, rfl⟩
      constructor
      · apply (h₁ A).1
        exact (r₁ f).symm.trans ((congrArg (j₁ ≫ ·) h).trans (r₁ g))
      · apply (h₂ A).1
        exact (r₂ f).symm.trans ((congrArg (j₂ ≫ ·) h).trans (r₂ g))
    · intro g
      obtain ⟨a, ha⟩ := (h₁ A).2 (j₁ ≫ g)
      obtain ⟨b, hb⟩ := (h₂ A).2 (j₂ ≫ g)
      obtain ⟨f, ⟨fa, fb⟩, _⟩ := hQ a b
      refine ⟨f, (hP (j₁ ≫ g) (j₂ ≫ g)).unique ?_ ⟨rfl, rfl⟩⟩
      change j₁ ≫ u ≫ ι.map f = j₁ ≫ g ∧ j₂ ≫ u ≫ ι.map f = j₂ ≫ g
      rw [r₁, r₂, fa, fb]
      exact ⟨ha, hb⟩
  · intro C D _ _ ι T X u
    constructor
    · intro h A
      constructor
      · intro f g e
        have eq : f.unop = g.unop := (h A.unop).1 (congrArg Quiver.Hom.unop e)
        exact congrArg Quiver.Hom.op eq
      · intro g
        obtain ⟨f, hf⟩ := (h A.unop).2 g.unop
        exact ⟨f.op, congrArg Quiver.Hom.op hf⟩
    · intro h A
      constructor
      · intro f g e
        have eq : f.op = g.op := (h (Opposite.op A)).1 (congrArg Quiver.Hom.op e)
        exact congrArg Quiver.Hom.unop eq
      · intro g
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 g.op
        exact ⟨f.unop, congrArg Quiver.Hom.unop hf⟩
  · intro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hne hα hex
    obtain ⟨X, u, hu⟩ := hex
    obtain ⟨f, hf⟩ := (hu A).2 α
    change u ≫ ι.map f = α at hf
    have hfz : f = zD X := by
      apply htf
      apply (hu A).1
      exact (htwo X u f).trans ((congrArg twoC hf).trans (hα.trans (hz X u).symm))
    exact hne (hf.symm.trans (hfz ▸ hz X u))
