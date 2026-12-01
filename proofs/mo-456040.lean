import OMAStatements.S_mo_456040

open CategoryTheory Simplicial Opposite
open OMA.S_mo_456040

universe u

/-- A diagram in a preorder is determined by its monotone map of objects. -/
private def nerveIsoChains (P : Type u) [Preorder P] : nerve P ≅ chains P :=
  NatIso.ofComponents
    (fun Δ => (OrderHom.equivFunctor (X := Fin (Δ.unop.len + 1)) (Y := P)).symm.toIso)
    (by intros; rfl)

/-- A simplicial map acts on the simplex labels and preserves the barycentric coordinates. -/
private def realizationMap {S T : SSet.{u}} (η : S ⟶ T) :
    Realization S → Realization T :=
  Quot.lift (fun p : Pieces S => chart T p.1 (η.app _ p.2.1) p.2.2) (by
    intro a b hab
    cases hab with
    | reindex n m f c a =>
      change chart T n (η.app _ (S.map f.op c)) a =
        chart T m (η.app _ c) (pushWeights f.toOrderHom a)
      have h := congrArg (fun k : S.obj (op (SimplexCategory.mk m)) ⟶
        T.obj (op (SimplexCategory.mk n)) => k c) (η.naturality f.op)
      change η.app _ (S.map f.op c) = T.map f.op (η.app _ c) at h
      rw [h]
      exact Quot.sound (Gluing.reindex n m f (η.app _ c) a))

private theorem continuous_realizationMap {S T : SSet.{u}} (η : S ⟶ T) :
    Continuous (realizationMap η) := by
  refine continuous_iSup_dom.mpr fun n => continuous_iSup_dom.mpr fun c => ?_
  apply continuous_coinduced_dom.mpr
  change Continuous (chart T n (η.app _ c))
  exact continuous_iSup_rng (i := n)
    (continuous_iSup_rng (i := η.app _ c) continuous_coinduced_rng)

private def realizationHomeomorph {S T : SSet.{u}} (e : S ≅ T) :
    Realization S ≃ₜ Realization T where
  toFun := realizationMap e.hom
  invFun := realizationMap e.inv
  left_inv x := by
    refine Quot.inductionOn x ?_
    rintro ⟨n, c, a⟩
    change chart S n (e.inv.app _ (e.hom.app _ c)) a = chart S n c a
    rw [Iso.hom_inv_id_app_apply]
  right_inv x := by
    refine Quot.inductionOn x ?_
    rintro ⟨n, c, a⟩
    change chart T n (e.hom.app _ (e.inv.app _ c)) a = chart T n c a
    rw [Iso.inv_hom_id_app_apply]
  continuous_toFun := continuous_realizationMap e.hom
  continuous_invFun := continuous_realizationMap e.inv

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  constructor
  · intro P _
    exact ⟨⟨nerveIsoChains P⟩, ⟨realizationHomeomorph (nerveIsoChains P)⟩⟩
  · intro P _ n c
    exact PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c
