import OMAStatements.S_mo_418434

open CategoryTheory OMA.S_mo_418434

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418434.main) := by
  intro h
  let M := Multiplicative (ZMod 2)
  let X := SingleObj M
  let I : X ⥤ X := 𝟭 X
  let η : 𝟭 X ⟶ I := 𝟙 I
  let μ : I ⋙ I ⟶ I := I.leftUnitor.hom
  have hMonad : MonadLaws I η μ := by
    simp [MonadLaws, I, η, μ]
  -- The nonidentity element of the abelian group defines a natural endomorphism.
  let g : M := Multiplicative.ofAdd (1 : ZMod 2)
  let α : I ⟶ I :=
    { app := fun _ => g
      naturality := by
        intro x y f
        let m : M := f
        change g * m = m * g
        exact mul_comm g m }
  let x : X := SingleObj.star M
  have hAlgebra : AlgebraLaws I η μ x (𝟙 x) := by
    simp [AlgebraLaws, I, η, μ]
  have hUnit := (h X I I η μ η μ hMonad hMonad α x (𝟙 x) hAlgebra).1
  change (0 + (0 + 1) : ZMod 2) = 0 at hUnit
  simp at hUnit
