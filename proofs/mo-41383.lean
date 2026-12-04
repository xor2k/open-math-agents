import OMAStatements.S_mo_41383

open OMA.S_mo_41383
open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41383.main) := by
  intro h
  let f : Bool → Bool := id
  let g : Bool → Bool := fun _ => true
  have p (a : Bool) : f a ⟶ g a := by
    apply homOfLE
    cases a <;> decide
  obtain ⟨e⟩ := h Bool Bool f g p
  let x : InducedCategory Bool f := true
  let y : InducedCategory Bool f := false
  have m : e.functor.obj x ⟶ e.functor.obj y :=
    ⟨𝟙 (true : Bool)⟩
  have n : x ⟶ y :=
    e.unitIso.hom.app x ≫ e.inverse.map m ≫ e.unitIso.inv.app y
  have bad : true ≤ false := leOfHom n.hom
  exact (by decide : ¬ (true ≤ false)) bad
