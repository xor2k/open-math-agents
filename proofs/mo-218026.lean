import OMAStatements.S_mo_218026

open CategoryTheory

namespace OMA.H

universe u

private abbrev unitCat (A : Type u) : SmallCategory A where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private lemma gcf_to_unit {E : Type u}
    (F : @CategoryTheory.Functor E (unitCat E) PUnit.{u+1} (unitCat PUnit.{u+1})) :
    @OMA.S_mo_218026.GCF E PUnit.{u+1} (unitCat E) (unitCat PUnit.{u+1}) F := by
  letI : SmallCategory E := unitCat E
  letI : SmallCategory PUnit.{u+1} := unitCat PUnit.{u+1}
  intro X _ e b α
  refine ⟨e, ?_, 𝟙 e, ?_, ?_⟩
  · apply CategoryTheory.Functor.ext (F := e ⋙ F) (G := b)
    intro x
    exact Subsingleton.elim _ _
  · apply NatTrans.ext
    funext x
    rfl
  · intro t k ψ _
    refine ⟨{ hom := { app := fun _ => PUnit.unit }
              inv := { app := fun _ => PUnit.unit } }, ?_, ?_⟩
    · apply NatTrans.ext
      funext x
      rfl
    · apply NatTrans.ext
      funext x
      rfl

end OMA.H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro hmain
  letI : SmallCategory PUnit := OMA.H.unitCat PUnit
  letI : SmallCategory (ULift Bool) := OMA.H.unitCat (ULift Bool)
  let q : PUnit ⥤ ULift Bool :=
    { obj := fun _ => ULift.up true
      map := fun _ => PUnit.unit }
  let p : ULift Bool ⥤ PUnit :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit }
  have hp : OMA.S_mo_218026.GCF p := OMA.H.gcf_to_unit p
  have hqp : OMA.S_mo_218026.GCF (q ⋙ p) := OMA.H.gcf_to_unit (q ⋙ p)
  have hq : OMA.S_mo_218026.GCF q :=
    hmain PUnit (ULift Bool) PUnit q p hp hqp
  let e : PUnit ⥤ PUnit := CategoryTheory.Functor.id PUnit
  let b : PUnit ⥤ ULift Bool :=
    { obj := fun _ => ULift.up false
      map := fun _ => PUnit.unit }
  let α : b ⟶ e ⋙ q := { app := fun _ => PUnit.unit }
  obtain ⟨s, hs, _⟩ := hq PUnit e b α
  have hobj := congrArg (fun F : PUnit ⥤ ULift Bool => (F.obj PUnit.unit).down) hs
  change true = false at hobj
  cases hobj
