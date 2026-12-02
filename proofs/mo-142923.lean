import OMAStatements.S_mo_142923

/-!
The category of pointed sets has a map that identifies two non-basepoints
while the fiber over the basepoint is a singleton. Its kernel arrow is zero,
so the coimage projection is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.Mo142923

private abbrev PointedSets := Under (PUnit : Type)

private abbrev pointed {A : Type} (a : A) : PointedSets :=
  Under.mk (↾fun _ : PUnit => a)

private abbrev basepoint (X : PointedSets) : X.right := X.hom PUnit.unit

private theorem map_basepoint {X Y : PointedSets} (f : X ⟶ Y) :
    f.right (basepoint X) = basepoint Y :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

private theorem pointedSets_hasZeroObject : HasZeroObject PointedSets := by
  refine ⟨⟨Under.mk (𝟙 (PUnit : Type)), ?_⟩⟩
  constructor
  · intro Y
    exact ⟨⟨⟨Under.mkIdInitial.to Y⟩, fun f => Under.mkIdInitial.hom_ext f _⟩⟩
  · intro Y
    refine ⟨⟨⟨Under.homMk (↾fun _ : Y.right => PUnit.unit) ?_⟩, fun f => ?_⟩⟩
    · ext x
      exact Subsingleton.elim (α := PUnit) _ _
    · apply Under.UnderMorphism.ext
      ext x
      exact Subsingleton.elim (α := PUnit) _ _

private instance pointedSets_zeroMorphisms : HasZeroMorphisms PointedSets where
  zero X Y := ⟨Under.homMk (↾fun _ : X.right => basepoint Y) (by ext x; cases x; rfl)⟩
  comp_zero _ _ := Under.UnderMorphism.ext rfl
  zero_comp := by
    intro X Y Z f
    apply Under.UnderMorphism.ext
    ext x
    exact map_basepoint f

private theorem pointedSets_wellPowered : WellPowered.{0} PointedSets := by
  constructor
  intro X
  let (S : Subobject X) : Mono S.arrow.right := Under.mono_right_of_mono S.arrow
  let forgetSubobject (S : Subobject X) : Subobject X.right := Subobject.mk S.arrow.right
  apply small_of_injective (f := forgetSubobject)
  intro S T h
  change Subobject.mk S.arrow.right = Subobject.mk T.arrow.right at h
  let e := Subobject.isoOfMkEqMk S.arrow.right T.arrow.right h
  have he : e.hom ≫ T.arrow.right = S.arrow.right := Subobject.ofMkLEMk_comp h.le
  have hpoint : (S : PointedSets).hom ≫ e.hom = (T : PointedSets).hom := by
    apply (cancel_mono T.arrow.right).mp
    rw [Category.assoc, he, Under.w, Under.w]
  exact Subobject.eq_of_comm (Under.isoMk e hpoint) (Under.UnderMorphism.ext he)

private abbrev X : PointedSets := pointed (none : Option Bool)
private abbrev Y : PointedSets := pointed (none : Option Unit)

private def fold : X ⟶ Y := Under.homMk (↾Option.map fun _ => ()) rfl

private theorem fold_not_mono : ¬ Mono fold := by
  intro h
  let left : Y ⟶ X := Under.homMk (↾Option.map fun _ => false) rfl
  let right : Y ⟶ X := Under.homMk (↾Option.map fun _ => true) rfl
  have he : left ≫ fold = right ≫ fold := by
    apply Under.UnderMorphism.ext
    ext x
    cases x <;> rfl
  have hEq : left = right := (cancel_mono fold).mp he
  have impossible : some false = some true :=
    congrArg (fun g : Y ⟶ X => g.right (some ())) hEq
  cases impossible

private theorem kernel_fold_zero : kernel.ι fold = 0 := by
  apply Under.UnderMorphism.ext
  ext x
  have he := ConcreteCategory.congr_hom
    (congrArg (fun g : kernel fold ⟶ Y => g.right) (kernel.condition fold)) x
  change Option.map (fun _ => ()) ((kernel.ι fold).right x) = none at he
  change (kernel.ι fold).right x = none
  exact Option.map_eq_none_iff.mp he

end OMA.Mo142923

open OMA.Mo142923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  let : HasZeroObject PointedSets := pointedSets_hasZeroObject
  let : WellPowered.{0} PointedSets := pointedSets_wellPowered
  let : Mono (Abelian.factorThruCoimage fold) := h PointedSets fold
  have : IsIso (Abelian.coimage.π fold) := by
    change IsIso (cokernel.π (kernel.ι fold))
    rw [kernel_fold_zero]
    infer_instance
  apply fold_not_mono
  rw [← Abelian.coimage.fac fold]
  infer_instance
