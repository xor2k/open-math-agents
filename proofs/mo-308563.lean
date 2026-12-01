import OMAStatements.S_mo_308563

open CategoryTheory

/-- On the two-element chain, the discrete presheaf represented by zero has an object at zero
and no objects at one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308563.main) := by
  intro h
  let P : (Fin 2)ᵒᵖ ⥤ Cat.{0, 0} := yoneda.obj (0 : Fin 2) ⋙ typeToCat
  let H : (Fin 2)ᵒᵖ × Fin 2 ⥤ Fin 2 := CategoryTheory.Prod.snd _ _
  let X : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 0)
  let Y : (Fin 2)ᵒᵖ × Fin 2 := (Opposite.op 0, 1)
  let f : X ⟶ Y := (𝟙 (Opposite.op (0 : Fin 2)), homOfLE (by decide : (0 : Fin 2) ≤ 1))
  obtain ⟨F⟩ := h (Fin 2) P H X Y f
  let x : P.obj (Opposite.op (H.obj X)) := Discrete.mk (𝟙 (0 : Fin 2))
  have y : Discrete ((1 : Fin 2) ⟶ 0) := F.obj x
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom y.as)
