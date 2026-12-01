import OMAStatements.S_mo_500554

open CategoryTheory CategoryTheory.Limits

-- In Mario Carneiro's MathOverflow argument, each component is epic because it is a coequalizer map.
theorem OMA.solution : type_of% @OMA.S_mo_500554.main := by
  intro A B C _ _ _ _ R U F F' adj _ h
  let appEpi (X : A) : Epi ((Functor.whiskerLeft R adj.counit).app X) :=
    epi_of_isColimit_cofork (h (R.obj X))
  exact NatTrans.epi_of_epi_app _
