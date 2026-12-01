import OMAStatements.S_mo_39936

open CategoryTheory OMA.S_mo_39936

/-- Precomposition with the quotient determines the forward map of a compatible isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  rcases h with ⟨e, he⟩
  let : Epi p.quotient := p.epi
  refine ⟨e, he, ?_⟩
  intro e' he'
  exact Iso.ext ((cancel_epi p.quotient).mp (he'.trans he.symm))
