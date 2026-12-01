import OMAStatements.S_mo_385211

open AlgebraicGeometry CategoryTheory OMA.S_mo_385211

universe u v

/-- Zero homomorphisms provide a morphism between any two unitless rings, while
a nonempty scheme has no morphism to the empty scheme. -/
private theorem noDuality :
    ¬ Nonempty (Scheme.{u} ≌ UnitlessCommRing.{v}ᵒᵖ) := by
  rintro ⟨e⟩
  let X : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let Y : Scheme.{u} := ∅
  let z : (e.functor.obj Y).unop ⟶ (e.functor.obj X).unop :=
    (0 : (e.functor.obj Y).unop.carrier →ₙ+* (e.functor.obj X).unop.carrier)
  let f : X ⟶ Y := e.functor.preimage z.op
  obtain ⟨x⟩ : Nonempty X :=
    (inferInstance : Nonempty (PrimeSpectrum (ULift.{u} ℤ)))
  exact isEmptyElim (f x)

theorem OMA.solution : type_of% @OMA.S_mo_385211.main :=
  noDuality
