import OMAStatements.S_mo_390379

open CategoryTheory OMA.S_mo_390379

theorem OMA.solution : type_of% @OMA.S_mo_390379.main := by
  intro B _ E _ p hiso S s
  let vertical (e : Aut s.1) (h : p.IsHomLift (𝟙 S) e.hom) : VerticalAut p S s :=
    { hom := ⟨e.hom, h⟩
      inv := ⟨e.inv, @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ (Iso.refl S) e h⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id }
  refine ⟨?_, ?_, fun φ ψ => hiso φ ψ.1 ψ.2, ?_, ?_⟩
  · clear vertical
    rcases s with ⟨x, rfl⟩
    letI := stackAutGroup p (p.obj x) ⟨x, rfl⟩
    refine ⟨{ toFun := fun g => g.1.2
              invFun := fun e => ⟨(p.mapIso e, e), IsHomLift.map p e.hom⟩
              left_inv := ?_
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }⟩
    intro g
    apply Subtype.ext
    refine Prod.ext (Iso.ext ?_) rfl
    have := g.2
    change p.map g.1.2.hom = g.1.1.hom
    simpa using IsHomLift.fac' p g.1.1.hom g.1.2.hom
  · let proj : StackAut p S s →* Aut S :=
      { toFun := fun g => g.1.1
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let incl : VerticalAut p S s →* StackAut p S s :=
      { toFun := fun a => ⟨(1, { hom := a.hom.1
                                 inv := a.inv.1
                                 hom_inv_id := congrArg Subtype.val a.hom_inv_id
                                 inv_hom_id := congrArg Subtype.val a.inv_hom_id }), a.hom.2⟩
        map_one' := Subtype.ext (Prod.ext rfl (Iso.ext rfl))
        map_mul' := fun _ _ => Subtype.ext (Prod.ext (one_mul _).symm (Iso.ext rfl)) }
    refine ⟨proj, fun _ => rfl, incl, ?_, ?_⟩
    · intro a b h
      exact Iso.ext (Subtype.ext (congrArg (fun g : StackAut p S s => g.1.2.hom) h))
    · intro g
      constructor
      · intro h
        change g.1.1 = 1 at h
        have hg := g.2
        rw [h] at hg
        exact ⟨vertical g.1.2 hg, Subtype.ext (Prod.ext h.symm (Iso.ext rfl))⟩
      · rintro ⟨a, rfl⟩
        rfl
  · intro φ f g
    letI := hiso φ f.1 f.2
    letI := hiso φ g.1 g.2
    let e := (asIso g.1).trans (asIso f.1).symm
    have he : p.IsHomLift (𝟙 S) e.hom := by
      have hf := @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _ φ (asIso f.1) f.2
      have hg := g.2
      rw [← φ.hom_inv_id]
      change p.IsHomLift (φ.hom ≫ φ.inv) (g.1 ≫ (asIso f.1).inv)
      infer_instance
    have ha : (vertical e he).hom.1 ≫ f.1 = g.1 := by
      change (g.1 ≫ inv f.1) ≫ f.1 = g.1
      simp
    refine ⟨vertical e he, ha, fun a h => Iso.ext (Subtype.ext ?_)⟩
    exact (cancel_mono f.1).mp (h.trans ha.symm)
  · intro T t U
    let act (g : StackAut p S s) (x : FiberProdPt p s t U) : FiberProdPt p s t U :=
      ⟨x.1, x.2.1 ≫ g.1.2.hom, x.2.2⟩
    have unit : ∀ x, act 1 x = x := by
      rintro ⟨x, a, b⟩
      change (⟨x, a ≫ 𝟙 s.1, b⟩ : FiberProdPt p s t U) = ⟨x, a, b⟩
      rw [Category.comp_id]
    have mult : ∀ g h x, act (g * h) x = act g (act h x) := by
      intro g h x
      exact congrArg (fun a => (⟨x.1, a, x.2.2⟩ : FiberProdPt p s t U))
        (Category.assoc x.2.1 h.1.2.hom g.1.2.hom).symm
    let A : MulAction (StackAut p S s) (FiberProdPt p s t U) :=
      { smul := act
        one_smul := unit
        mul_smul := mult }
    refine ⟨A, ?_, ?_⟩
    · intro g x
      have := g.2
      refine ⟨rfl, ?_⟩
      rw [p.map_comp, Category.assoc, Category.assoc]
      exact congrArg (p.map x.2.1 ≫ ·) (IsHomLift.commSq p g.1.1.hom g.1.2.hom).w
    · let R := fiberProdSetoid p s t U
      let qact (g : StackAut p S s) : Quotient R → Quotient R :=
        Quotient.map (act g) (by
          intro x y h
          obtain ⟨i, ha, hb⟩ := h
          refine ⟨i, ?_, hb⟩
          change i.hom.1 ≫ y.2.1 ≫ g.1.2.hom = x.2.1 ≫ g.1.2.hom
          rw [← Category.assoc, ha])
      let Q : MulAction (StackAut p S s) (Quotient R) :=
        { smul := qact
          one_smul := fun q => Quotient.inductionOn q fun x =>
            congrArg (Quotient.mk R) (unit x)
          mul_smul := fun g h q => Quotient.inductionOn q fun x =>
            congrArg (Quotient.mk R) (mult g h x) }
      exact ⟨Q, fun _ _ => rfl⟩
