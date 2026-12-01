import OMAStatements.S_mo_297753

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_297753.main := by
  intro X Y Z f g hf hsurj hagree
  have hcover := Precoverage.generate_mem_toGrothendieck f.singleton_mem_fppfPrecoverage
  have hsheaf : Presieve.IsSheafFor (yoneda.obj Z) (Presieve.singleton f) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fppfTopology) (yoneda.obj Z)).isSheafFor _ hcover
  refine (Presieve.isSheafFor_singleton.mp hsheaf) g (fun p₁ p₂ hp ↦ ?_)
  change p₁ ≫ g = p₂ ≫ g
  simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
    congrArg (fun k ↦ pullback.lift p₁ p₂ hp ≫ k) hagree
