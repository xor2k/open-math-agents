import OMAStatements.S_mo_271096

open OMA.S_mo_271096
open CategoryTheory Opposite

universe u v

namespace OMA.Mo271096

variable {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}

def idealSubfunctor (I : Ideals J) : Subfunctor (OneP C) where
  obj X := fun _ => unop X ∈ I.val
  map := by
    intro X Y f x hx
    exact I.property.1 f.unop hx

def idealSubOne (I : Ideals J) : SubOne J := by
  refine ⟨idealSubfunctor I, ?_⟩
  intro X S hS x hx
  have hX : X ∈ I.val := I.property.2 X S hS (fun f hf => (x f hf).property)
  refine ⟨⟨PUnit.unit, hX⟩, ?_, ?_⟩
  · intro Y f hf
    exact Subtype.ext (@Subsingleton.elim PUnit.{1} _ _ _)
  · intro y hy
    exact Subtype.ext (@Subsingleton.elim PUnit.{1} _ _ _)

def subOneIdeal (F : SubOne J) : Ideals J := by
  refine ⟨{ X | PUnit.unit ∈ F.val.obj (op X) }, ?_, ?_⟩
  · intro X Y f hx
    exact F.val.map f.op hx
  · intro X S hS h
    let x : Presieve.FamilyOfElements F.val.toFunctor S.arrows :=
      fun Y f hf => ⟨PUnit.unit, h f hf⟩
    have hx : x.Compatible := by
      unfold Presieve.FamilyOfElements.Compatible
      intros
      exact Subtype.ext (@Subsingleton.elim PUnit.{1} _ _ _)
    obtain ⟨t, _, _⟩ := F.property S hS x hx
    have ht := t.property
    have he : t.val = PUnit.unit := @Subsingleton.elim PUnit.{1} _ _ _
    rwa [he] at ht

end OMA.Mo271096

open OMA.Mo271096

theorem OMA.solution : type_of% @OMA.S_mo_271096.main := by
  intro C _ J
  refine ⟨{
    toFun := idealSubOne
    invFun := subOneIdeal
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }⟩
  · intro I
    apply Subtype.ext
    rfl
  · intro F
    apply Subtype.ext
    ext X x
    change PUnit.unit ∈ F.val.obj (op (unop X)) ↔ x ∈ F.val.obj X
    have hx : x = PUnit.unit := @Subsingleton.elim PUnit.{1} _ _ _
    rw [hx]
  · intro I K
    constructor
    · intro h X hx
      exact h (op X) (show PUnit.unit ∈ (idealSubOne I).val.obj (op X) from hx)
    · intro h X x hx
      exact h hx
