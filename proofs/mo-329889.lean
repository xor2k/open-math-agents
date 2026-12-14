import OMAStatements.S_mo_329889

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj hG
  constructor
  · intro h M
    haveI : IsIso adj.unit := inferInstance
    infer_instance
  · intro hu
    haveI hc : ∀ N : D, IsIso (adj.counit.app N) := by
      intro N
      haveI : IsIso (G.map (adj.counit.app N)) :=
        isIso_of_hom_comp_eq_id _ (adj.right_triangle_components N)
      exact isIso_of_reflects_iso _ G
    exact inferInstanceAs (adj.toEquivalence.inverse.IsEquivalence)
