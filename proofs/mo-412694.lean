import OMAStatements.S_mo_412694

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_412694.main := by
  intro C _ F A hA
  let B : Endofunctor.Algebra F := ⟨F.obj A.a, F.map A.str⟩
  let u : A ⟶ B := hA.to B
  let v : B ⟶ A := ⟨A.str, rfl⟩
  have e : u.f ≫ A.str = 𝟙 A.a :=
    congrArg (fun g : A ⟶ A => g.f) (hA.hom_ext (u ≫ v) (𝟙 A))
  refine ⟨⟨u.f, ?_, e⟩⟩
  calc
    A.str ≫ u.f = F.map u.f ≫ F.map A.str := u.h.symm
    _ = F.map (u.f ≫ A.str) := (F.map_comp _ _).symm
    _ = 𝟙 _ := by rw [e, F.map_id]
