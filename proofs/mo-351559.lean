import OMAStatements.S_mo_351559

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_351559.main := by
  intro C _ _ _
  let hF : (skeletonEquivalence C).functor.Braided :=
    { braided X Y := by
        let F := (skeletonEquivalence C).functor
        change Functor.LaxMonoidal.μ F X Y ≫
          F.map (F.preimageIso ((Functor.Monoidal.μIso F X Y).symm ≪≫
            β_ (F.obj X) (F.obj Y) ≪≫ Functor.Monoidal.μIso F Y X)).hom = _
        simp [F, Functor.preimageIso_hom] }
  let S : SymmetricCategory (Skeleton C) :=
    letI := hF
    SymmetricCategory.ofFaithful (skeletonEquivalence C).functor
  exact ⟨S, ⟨hF⟩, skeleton_skeletal C,
    Skeleton.toSkeleton_tensorObj, rfl⟩
