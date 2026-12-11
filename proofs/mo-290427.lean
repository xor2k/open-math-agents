import OMAStatements.S_mo_290427

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290427.main := by
  intro C
  have : nerveFunctor.Full := nerveFunctor.fullyfaithful.full
  have : nerveFunctor.Faithful := nerveFunctor.fullyfaithful.faithful
  exact ⟨asIso (nerveAdjunction.counit.app C)⟩
