import OMAStatements.S_mo_244403

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_244403.main := by
  intro C _ _ X _
  dsimp only
  let F := GaloisCategory.getFiberFunctor C
  have isIsoOfSection {Y : C} [IsConnected Y] {f : Y ⟶ X}
      (splits : ∃ s : X ⟶ Y, s ≫ f = 𝟙 X) : IsIso f := by
    obtain ⟨s, hs⟩ := splits
    have : Epi s := epi_of_nonempty_of_isConnected F s
    refine ⟨⟨s, ?_, hs⟩⟩
    apply (cancel_epi s).mp
    simp [← Category.assoc, hs]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro closed A _ f
    have : Epi f := epi_of_nonempty_of_isConnected F f
    exact isIsoOfSection (closed A f)
  · intro isIsoFromGalois Y _ f _
    obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F Y
    have : IsIso (g ≫ f) := isIsoFromGalois A (g ≫ f)
    exact ⟨inv (g ≫ f) ≫ g, by simp⟩
  · intro closed
    obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F X
    have : Epi g := epi_of_nonempty_of_isConnected F g
    have : IsIso g := isIsoOfSection (closed A g)
    -- Conjugation transports the transitive automorphism action along the isomorphism.
    apply (isGalois_iff_pretransitive F X).mpr
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := surjective_on_fiber_of_epi F g x
    obtain ⟨b, rfl⟩ := surjective_on_fiber_of_epi F g y
    have : MulAction.IsPretransitive (Aut A) (F.obj A) :=
      isPretransitive_of_isGalois F A
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut A) a b
    refine ⟨(asIso g).symm ≪≫ σ ≪≫ asIso g, ?_⟩
    change F.map σ.hom a = b at hσ
    change F.map (inv g ≫ σ.hom ≫ g) (F.map g a) = F.map g b
    rw [← FintypeCat.comp_apply, ← F.map_comp]
    simp [Functor.map_comp, hσ]
