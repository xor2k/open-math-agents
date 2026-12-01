import OMAStatements.S_mo_437816

open CategoryTheory OMA.S_mo_437816

theorem OMA.solution : type_of% @OMA.S_mo_437816.main := by
  rintro ⟨C, cat, a, b, ⟨e⟩⟩
  let low : Ana := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => false, fun _ _ => le_rfl⟩
  let high : Ana := ⟨PUnit, ⟨PUnit.unit⟩, fun _ => true, fun _ _ => le_rfl⟩
  let f : low ⟶ high := ⟨PUnit.unit, fun _ _ => Bool.false_le true⟩
  have : IsIso (e.functor.map f) := inferInstance
  have : IsIso f := isIso_of_reflects_iso f e.functor
  have h : true ≤ false := Trans.component (inv f) PUnit.unit PUnit.unit
  exact (by decide : ¬ true ≤ false) h
