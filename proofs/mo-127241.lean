import OMAStatements.S_mo_127241

theorem OMA.solution : type_of% @OMA.S_mo_127241.main := by
  intro F P arr bot box mp weaken distribute explode necessitate boxDistrib boxIterate fixedPoint
  obtain ⟨g, gToNegBoxG, negBoxGToG⟩ := fixedPoint
  -- The second implicational axiom gives modus ponens under a common antecedent,
  -- as in the deduction lemma of proofs/mo-483878.lean.
  have mpUnder {a b c : F} (habc : P (arr a (arr b c))) (hab : P (arr a b)) :
      P (arr a c) :=
    mp _ _ (mp _ _ (distribute a b c) habc) hab
  have compose {a b c : F} (hab : P (arr a b)) (hbc : P (arr b c)) :
      P (arr a c) :=
    mpUnder (mp _ _ (weaken (arr b c) a) hbc) hab
  have boxGToBoxNegBoxG : P (arr (box g) (box (arr (box g) bot))) :=
    mp _ _ (boxDistrib g (arr (box g) bot)) (necessitate _ gToNegBoxG)
  have boxGToBoxBot : P (arr (box g) (box bot)) :=
    mpUnder (compose boxGToBoxNegBoxG (boxDistrib (box g) bot)) (boxIterate g)
  constructor
  · intro consistency
    have negBoxG : P (arr (box g) bot) := compose boxGToBoxBot consistency
    have provedG : P g := mp _ _ negBoxGToG negBoxG
    exact mp _ _ negBoxG (necessitate g provedG)
  · exact mp _ _ (explode (arr (box bot) bot))
