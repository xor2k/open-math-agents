import OMAStatements.S_mo_468334

/-!
The full inclusion from the category on a two-element set into the category on a
two-element set and a singleton is a counterexample. Every target object is a
retract of the two-element set. A transformation defined on the image extends
uniquely by composing with the inclusion and projection of each retract.
-/

open CategoryTheory

namespace Mo468334Disproof

universe u

private def fullyFaithfulRestriction {C D X : Type u}
    [Category.{u} C] [Category.{u} D] [Category.{u} X] {F : C ⥤ D}
    (hF : F.FullyFaithful) (c : D → C) (s : ∀ d, Retract d (F.obj (c d))) :
    ((Functor.whiskeringLeft C D X).obj F).FullyFaithful where
  preimage {φ ψ} τ :=
    { app := fun d => φ.map (s d).i ≫ τ.app (c d) ≫ ψ.map (s d).r
      naturality := by
        intro a b f
        let g := hF.preimage ((s a).r ≫ f ≫ (s b).i)
        have hi : f ≫ (s b).i = (s a).i ≫ F.map g := by simp [g]
        have hr : F.map g ≫ (s b).r = (s a).r ≫ f := by simp [g]
        have hn := τ.naturality_assoc g (ψ.map (s b).r)
        change φ.map (F.map g) ≫ τ.app (c b) ≫ ψ.map (s b).r =
          τ.app (c a) ≫ ψ.map (F.map g) ≫ ψ.map (s b).r at hn
        calc
          φ.map f ≫ φ.map (s b).i ≫ τ.app (c b) ≫ ψ.map (s b).r =
              φ.map (s a).i ≫ φ.map (F.map g) ≫ τ.app (c b) ≫ ψ.map (s b).r := by
                simp only [← Category.assoc, ← φ.map_comp, hi]
          _ = φ.map (s a).i ≫ τ.app (c a) ≫ ψ.map (F.map g) ≫ ψ.map (s b).r := by rw [hn]
          _ = (φ.map (s a).i ≫ τ.app (c a) ≫ ψ.map (s a).r) ≫ ψ.map f := by
                simp only [Category.assoc, ← ψ.map_comp, hr] }
  map_preimage {φ ψ} τ := by
    apply NatTrans.ext
    funext x
    let d := F.obj x
    let g : c d ⟶ x := hF.preimage (s d).r
    have hn := τ.naturality g
    change φ.map (F.map g) ≫ τ.app x = τ.app (c d) ≫ ψ.map (F.map g) at hn
    simp only [Functor.FullyFaithful.map_preimage, g] at hn
    change φ.map (s d).i ≫ τ.app (c d) ≫ ψ.map (s d).r = τ.app x
    rw [← hn, ← Category.assoc, ← φ.map_comp, (s d).retract, φ.map_id, Category.id_comp]
  preimage_map {φ ψ} τ := by
    apply NatTrans.ext
    funext d
    change φ.map (s d).i ≫ τ.app (F.obj (c d)) ≫ ψ.map (s d).r = τ.app d
    rw [τ.naturality_assoc, ← ψ.map_comp, (s d).retract, ψ.map_id, Category.comp_id]

private def carrier (b : ULift.{u} Bool) : Type u :=
  if b.down then ULift.{u} Bool else PUnit.{u+1}

private abbrev Target := InducedCategory (Type u) carrier.{u}

private abbrev large : Target.{u} := ⟨true⟩

private abbrev small : Target.{u} := ⟨false⟩

private def select (_ : PUnit.{u+1}) : Target.{u} := large

private abbrev Source := InducedCategory Target.{u} select.{u}

private abbrev inclusion : Source.{u} ⥤ Target.{u} := inducedFunctor select

private def targetRetract (d : Target.{u}) : Retract d large := by
  obtain ⟨b⟩ := d
  cases b
  · refine ⟨InducedCategory.homMk (TypeCat.ofHom (fun _ => ⟨false⟩)),
      InducedCategory.homMk (TypeCat.ofHom (fun _ => PUnit.unit)), ?_⟩
    apply InducedCategory.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  · exact Retract.refl large

private theorem notEquivalence : ¬ inclusion.{u}.IsEquivalence := by
  intro h
  let e := inclusion.objObjPreimageIso small
  let e' : ULift.{u} Bool ≅ PUnit.{u+1} := (inducedFunctor carrier).mapIso e
  have hEq : e'.toEquiv ⟨true⟩ = e'.toEquiv ⟨false⟩ := Subsingleton.elim _ _
  exact Bool.noConfusion (congrArg ULift.down (e'.toEquiv.injective hEq))

end Mo468334Disproof

open OMA.S_mo_468334 Mo468334Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := by
  intro h
  apply notEquivalence
  apply h _ _ inclusion
  · intro X _ φ ψ
    let H := (fullyFaithfulInducedFunctor select).whiskeringRight X
    exact ⟨fun _ _ hαβ => H.map_injective hαβ, fun β => ⟨_, (H.isoEquiv.right_inv β).symm⟩⟩
  · intro X _ φ ψ
    let H := fullyFaithfulRestriction (X := X) (fullyFaithfulInducedFunctor select)
      (fun _ => PUnit.unit) targetRetract
    exact ⟨fun _ _ hαβ => H.map_injective hαβ, fun β => ⟨_, (H.isoEquiv.right_inv β).symm⟩⟩
