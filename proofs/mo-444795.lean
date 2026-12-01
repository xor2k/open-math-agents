import OMAStatements.S_mo_444795

open CategoryTheory Opposite OMA.S_mo_444795

section

private def point (X : Type) (x : X) : PUnit ⟶ X :=
  TypeCat.ofHom fun _ => x

-- Evaluation at the singleton is left adjoint to the Yoneda embedding of sets.
private def setYonedaEquiv (P : (Type)ᵒᵖ ⥤ Type) (Y : Type) :
    (P.obj (op PUnit) ⟶ Y) ≃ (P ⟶ yoneda.obj Y) where
  toFun g :=
    { app X := TypeCat.ofHom fun p => TypeCat.ofHom fun x => g (P.map (point X.unop x).op p)
      naturality X X' f := by
        ext p
        apply ConcreteCategory.hom_ext
        intro x
        change g (P.map (point X'.unop x).op (P.map f p)) =
          g (P.map (point X.unop (f.unop x)).op p)
        rw [← P.map_comp_apply]
        rfl }
  invFun α := TypeCat.ofHom fun p =>
    let g : PUnit ⟶ Y := α.app (op PUnit) p
    g PUnit.unit
  left_inv g := by
    ext p
    change g (P.map (point PUnit PUnit.unit).op p) = g p
    have h : (point PUnit PUnit.unit).op = 𝟙 (op PUnit) := by
      apply Quiver.Hom.unop_inj
      ext x
    simp [h]
  right_inv α := by
    ext X p
    apply ConcreteCategory.hom_ext
    intro x
    have h := ConcreteCategory.congr_hom (α.naturality (point X.unop x).op) p
    exact ConcreteCategory.congr_hom h PUnit.unit

private theorem setIsTotal : IsTotal (Type) := by
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivLeft setYonedaEquiv ?_⟩⟩
  intro P Y Y' g h
  rfl

local instance ordinalCategory : Category.{0} Ordinal.{0} where
  Hom a b := PLift (a ≤ b)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

-- The constant singleton presheaf on the ordinals has no map to a representable.
private theorem ordinalNotTotal : ¬ OMA.S_mo_444795.IsTotal Ordinal.{0} := by
  intro h
  obtain ⟨L, ⟨adj⟩⟩ := h.exists_leftAdjoint
  let P : Ordinal.{0}ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  let c := L.obj P
  have hc : Order.succ c ≤ c := ((adj.unit.app P).app (op (Order.succ c)) PUnit.unit).down
  exact (not_le_of_gt (Order.lt_succ c)) hc

private noncomputable def initialSegment : Ordinal.{0} ⥤ Type where
  obj a := Shrink.{0} (Set.Iio a)
  map {a b} f := TypeCat.ofHom fun x =>
    equivShrink (Set.Iio b)
      ⟨((equivShrink (Set.Iio a)).symm x).1,
        ((equivShrink (Set.Iio a)).symm x).2.trans_le f.down⟩
  map_id a := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

private noncomputable def ordinalTag (a : Ordinal.{0}) (x : initialSegment.obj a) :
    Ordinal.{0} :=
  ((equivShrink (Set.Iio a)).symm x).1

@[simp] private theorem ordinalTag_map {a b : Ordinal.{0}} (f : a ⟶ b)
    (x : initialSegment.obj a) : ordinalTag b (initialSegment.map f x) = ordinalTag a x := by
  change ((equivShrink (Set.Iio b)).symm
    (equivShrink (Set.Iio b) ⟨ordinalTag a x, _⟩)).1 = ordinalTag a x
  rw [Equiv.symm_apply_apply]

private noncomputable def tagCocone {K : Type 1} [Category.{0} K] (φ : Kᵒᵖ ⥤ Type)
    (d : K ⥤ Ordinal.{0}) (a : Ordinal.{0}) :
    φ ⟶ (d ⋙ initialSegment).op ⋙ yoneda.obj Bool := by
  classical
  refine
    { app X := TypeCat.ofHom fun _ => TypeCat.ofHom fun x =>
        decide (ordinalTag (d.obj X.unop) x = a)
      naturality X Y f := ?_ }
  ext p
  apply ConcreteCategory.hom_ext
  intro x
  change decide (ordinalTag (d.obj Y.unop) x = a) =
    decide (ordinalTag (d.obj X.unop) (initialSegment.map (d.map f.unop) x) = a)
  rw [ordinalTag_map]

private def supportedValues {K : Type 1} [Category.{0} K] (φ : Kᵒᵖ ⥤ Type)
    (d : K ⥤ Ordinal.{0}) : Set Ordinal.{0} :=
  {a | ∃ k : K, Nonempty (φ.obj (op k)) ∧ a = d.obj k}

-- Boolean cocones distinguish all ordinal tags that occur in the weighted diagram.
private theorem boundedSupport {K : Type 1} [Category.{0} K] (φ : Kᵒᵖ ⥤ Type)
    (d : K ⥤ Ordinal.{0}) (h : HasWeightedColimit φ (d ⋙ initialSegment)) :
    BddAbove (supportedValues φ d) := by
  classical
  obtain ⟨c, unit, hc⟩ := h
  by_contra hb
  have above (a : Ordinal.{0}) : ∃ k : K, ∃ _ : φ.obj (op k), a < d.obj k := by
    obtain ⟨b, ⟨k, ⟨p⟩, rfl⟩, hab⟩ := not_bddAbove_iff.mp hb a
    exact ⟨k, p, hab⟩
  choose k p hk using above
  let x (a : Ordinal.{0}) : initialSegment.obj (d.obj (k a)) :=
    equivShrink (Set.Iio (d.obj (k a))) ⟨a, hk a⟩
  let inject (a : Ordinal.{0}) : c :=
    let g : initialSegment.obj (d.obj (k a)) ⟶ c := unit.app (op (k a)) (p a)
    g (x a)
  have distinguish (a : Ordinal.{0}) : ∃ g : c ⟶ Bool,
      ∀ b : Ordinal.{0}, g (inject b) = decide (b = a) := by
    obtain ⟨g, hg⟩ := (hc Bool).surjective (tagCocone φ d a)
    refine ⟨g, fun b => ?_⟩
    have happ := types_congr_hom (NatTrans.congr_app hg (op (k b))) (p b)
    have hx := types_congr_hom (X := initialSegment.obj (d.obj (k b))) (Y := Bool) happ (x b)
    change g (inject b) = decide (ordinalTag (d.obj (k b)) (x b) = a) at hx
    simpa [ordinalTag, x] using hx
  apply not_injective_of_ordinal inject
  intro a b hab
  obtain ⟨g, hg⟩ := distinguish a
  simpa [hg a, hg b, eq_comm] using congrArg (fun z : c => g z) hab

-- The weighted colimit in the ordinal preorder is the supremum of the supported values.
private theorem ordinalWeightedColimit {K : Type 1} [Category.{0} K] (φ : Kᵒᵖ ⥤ Type)
    (d : K ⥤ Ordinal.{0}) (h : BddAbove (supportedValues φ d)) :
    HasWeightedColimit φ d := by
  let c := sSup (supportedValues φ d)
  let unit : φ ⟶ d.op ⋙ yoneda.obj c :=
    { app X := TypeCat.ofHom fun p => ⟨le_csSup h ⟨X.unop, ⟨p⟩, rfl⟩⟩
      naturality _ Y _ := by
        ext p
        exact @Subsingleton.elim (PLift (d.obj Y.unop ≤ c)) inferInstance _ _ }
  refine ⟨c, unit, fun a => ⟨fun _ _ _ => @Subsingleton.elim (PLift (c ≤ a)) inferInstance _ _, ?_⟩⟩
  intro α
  have ha : c ≤ a := (csSup_le_iff' h).2 (by
    rintro _ ⟨k, ⟨p⟩, rfl⟩
    exact (α.app (op k) p).down)
  refine ⟨⟨ha⟩, ?_⟩
  ext X p
  exact @Subsingleton.elim (PLift (d.obj X.unop ≤ a)) inferInstance _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444795.main) := by
  rintro ⟨Φ, hΦ⟩
  have hSet : IsCocompleteFor Φ (Type) := (hΦ _).2 setIsTotal
  apply ordinalNotTotal ((hΦ _).1 ?_)
  intro K _ φ hφ d
  exact ordinalWeightedColimit φ d (boundedSupport φ d (hSet K φ hφ (d ⋙ initialSegment)))

end
