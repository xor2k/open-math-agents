import OMAStatements.S_mo_428676

open CategoryTheory OMA.S_mo_428676

theorem OMA.solution : type_of% @OMA.S_mo_428676.main := by
  intro G X instG instX
  let e (x : X) : Aut (ActionGroupoid.mk (G := G) x) ≃* MulAction.stabilizer G x :=
    { toFun := fun f => ⟨f.hom.1, f.hom.2⟩
      invFun := fun g =>
        { hom := ⟨g.1, g.2⟩
          inv := ⟨g.1⁻¹, (g⁻¹).property⟩
          hom_inv_id := Subtype.ext (inv_mul_cancel g.1)
          inv_hom_id := Subtype.ext (mul_inv_cancel g.1) }
      left_inv := fun f => Iso.ext rfl
      right_inv := fun g => rfl
      map_mul' := fun f g => rfl }
  refine ⟨fun x => ⟨e x⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h g x hg
    haveI := h x
    have he : (⟨g, hg⟩ : MulAction.stabilizer G x) = 1 :=
      (e x).symm.injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val he
  · intro h x
    constructor
    intro f g
    apply (e x).injective
    exact Subtype.ext ((h _ x ((e x) f).2).trans (h _ x ((e x) g).2).symm)
  · intro h
    let F : ActionGroupoid G X ⥤ Discrete (MulAction.orbitRel.Quotient G X) :=
      { obj := fun x => Discrete.mk (Quotient.mk (MulAction.orbitRel G X) x.obj)
        map := fun {x y} f => Discrete.eqToHom (Eq.symm (Quotient.sound
          (show MulAction.orbitRel G X y.obj x.obj from ⟨f.1, f.2⟩)))
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    letI : F.Full := {
      map_surjective {x y} f := by
        have he : Quotient.mk (MulAction.orbitRel G X) y.obj =
            Quotient.mk (MulAction.orbitRel G X) x.obj := (Discrete.eq_of_hom f).symm
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact he))
        exact ⟨⟨g, hg⟩, Subsingleton.elim _ _⟩ }
    letI : F.Faithful := {
      map_injective {x y} f g _ := by
        apply Subtype.ext
        apply inv_mul_eq_one.mp
        apply h _ x.obj
        rw [mul_smul, g.2.trans f.2.symm, inv_smul_smul] }
    letI : F.EssSurj := {
      mem_essImage := by
        rintro ⟨q⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩ }
    letI : F.IsEquivalence := { }
    exact ⟨F.asEquivalence⟩
