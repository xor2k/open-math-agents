import OMAStatements.S_mo_370486

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  let ηJ : J ⋙ F ≅ J ⋙ G :=
    NatIso.ofComponents (fun i => asIso (η.app (J.obj i))) (fun f => η.naturality (J.map f))
  refine Function.bijective_iff_has_inverse.mpr ⟨fun β =>
    (Functor.Initial.extendCone.obj
      { pt := X
        π := Functor.whiskerLeft J β ≫ ηJ.inv }).π,
    ⟨fun α => ?_, fun β => ?_⟩⟩
  · ext c
    dsimp [Functor.Initial.extendCone]
    simp only [Category.assoc]
    have hinv : η.app (J.obj (Functor.Initial.lift J c)) ≫
        ηJ.inv.app (Functor.Initial.lift J c) = 𝟙 _ :=
      ηJ.hom_inv_id_app (Functor.Initial.lift J c)
    rw [reassoc_of% hinv]
    simpa using (α.naturality (Functor.Initial.homToLift J c)).symm
  · ext c
    dsimp [Functor.Initial.extendCone]
    simp only [Category.assoc]
    rw [η.naturality (Functor.Initial.homToLift J c)]
    have hinv : ηJ.inv.app (Functor.Initial.lift J c) ≫
        η.app (J.obj (Functor.Initial.lift J c)) = 𝟙 _ :=
      ηJ.inv_hom_id_app (Functor.Initial.lift J c)
    rw [reassoc_of% hinv]
    simpa using (β.naturality (Functor.Initial.homToLift J c)).symm
