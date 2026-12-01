import OMAStatements.S_mo_442829

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_442829

private theorem connectedComponents_le_betti_zero (X : TopCat.{0}) :
    Cardinal.mk (ConnectedComponents X) ≤ betti X 0 := by
  let toConnected : ZerothHomotopy X → ConnectedComponents X :=
    ZerothHomotopy.lift ConnectedComponents.mk (by
      intro x y path
      exact ConnectedComponents.coe_eq_coe'.2
        (pathComponent_subset_component y (show x ∈ pathComponent y from ⟨path.symm⟩)))
  have hsurj : Function.Surjective toConnected := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ZerothHomotopy.mk x, rfl⟩
  have hzero : betti X 0 = Cardinal.mk (ZerothHomotopy X) := by
    let e := X.singularHomology₀Iso (ModuleCat.of (ZMod 2) (ZMod 2)) ≪≫
      colimit.isoColimitCocone ⟨_, ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2)
        (ZerothHomotopy X)⟩
    exact e.toLinearEquiv.rank_eq.trans (rank_finsupp_self' (R := ZMod 2))
  rw [hzero]
  exact Cardinal.mk_le_of_surjective hsurj

theorem OMA.solution : type_of% @OMA.S_mo_442829.main := by
  intro m p k f _ hbetti
  exact (connectedComponents_le_betti_zero (TopCat.of (zeroSet m p f))).trans
    ((Cardinal.le_sum _ 0).trans hbetti)
