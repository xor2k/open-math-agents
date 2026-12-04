import OMAStatements.S_mo_335946

open OMA.S_mo_335946
open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_335946.main := by
  intro n k G H e A hA
  have inverse_naturality {S T : Schemeᵒᵖ} (f : S ⟶ T) (z : H.obj S) :
      e.inv.app T (H.map f z) = G.map f (e.inv.app S z) := by
    exact types_congr_hom (e.inv.naturality f) z
  let B (i : {I : Finset (Fin (n + 1)) // I.card = n - k}) : Chart H :=
    { mem := fun S z => (A i).mem S (e.inv.app (op S) z)
      restrict := by
        intro S T f z hz
        change (A i).mem T (e.inv.app (op T) (H.map f.op z))
        rw [inverse_naturality f.op z]
        exact (A i).restrict f hz }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro S z
    obtain ⟨U, hU, hchart⟩ := hA S (e.inv.app (op S) z)
    refine ⟨U, hU, ?_⟩
    intro i T f
    change (A i).mem T (e.inv.app (op T) (H.map f.op z)) ↔
      ∀ t : T, f t ∈ U i
    rw [inverse_naturality f.op z]
    exact hchart i T f
  · intro i S z
    exact Iff.rfl
  · intro i
    let component (S : Schemeᵒᵖ) :
        (A i).functor.obj S ≃ (B i).functor.obj S :=
      { toFun := fun x => ⟨e.hom.app S x.val, by
          change (A i).mem S.unop (e.inv.app S (e.hom.app S x.val))
          rw [e.hom_inv_id_app_apply S x.val]
          exact x.property⟩
        invFun := fun z => ⟨e.inv.app S z.val, z.property⟩
        left_inv := by
          intro x
          exact Subtype.ext (e.hom_inv_id_app_apply S x.val)
        right_inv := by
          intro z
          exact Subtype.ext (e.inv_hom_id_app_apply S z.val) }
    let a : (A i).functor ≅ (B i).functor :=
      NatIso.ofComponents (fun S => (component S).toIso) (by
        intro S T f
        refine ConcreteCategory.hom_ext _ _ (fun x => Subtype.ext ?_)
        change e.hom.app T (G.map f x.val) = H.map f (e.hom.app S x.val)
        exact types_congr_hom (e.hom.naturality f) x.val)
    exact ⟨a, fun S x => rfl⟩
