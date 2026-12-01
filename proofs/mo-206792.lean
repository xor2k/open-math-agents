import OMAStatements.S_mo_206792

open CategoryTheory OMA.S_mo_206792

universe u v

/-- The span of all arrows, with identities as unit and composition as multiplication. -/
private def spanOfCategory (O : Type u) [Category.{v} O] : SpanMonad O (Arrow O) where
  src := Arrow.left
  tgt := Arrow.right
  unit x := Arrow.mk (𝟙 x)
  mul f g h := Arrow.mk (f.hom ≫ eqToHom h ≫ g.hom)
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  unit_mul f := by simp
  mul_unit f := by simp
  assoc f g k h j := by simp only [Arrow.mk_hom, Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_206792.main := by
  intro O _
  let e (x y : O) : (x ⟶ y) ≃ (spanOfCategory O).Hom x y :=
    { toFun := fun f => ⟨Arrow.mk f, rfl, rfl⟩
      invFun := by
        rintro ⟨f, rfl, rfl⟩
        exact f.hom
      left_inv _ := rfl
      right_inv := by
        rintro ⟨f, rfl, rfl⟩
        exact Subtype.ext (Arrow.mk_eq f) }
  refine ⟨Arrow O, spanOfCategory O, e, fun _ => rfl, ?_⟩
  intro x y z f g
  change Arrow.mk (f ≫ g) = Arrow.mk (f ≫ eqToHom (rfl : y = y) ≫ g)
  simp
