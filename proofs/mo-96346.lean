import OMAStatements.S_mo_96346
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  haveI : PreservesFiniteLimits r := by
    haveI := adj.rightAdjoint_preservesLimits
    infer_instance
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  haveI : ∀ X : C, IsIso (adj.unit.app (G.obj (r.obj X))) := h
  let e : ((r ⋙ G) ⋙ l) ⋙ r ≅ r ⋙ G :=
    NatIso.ofComponents (fun X => (asIso (adj.unit.app (G.obj (r.obj X)))).symm) (by
      intro X Y f
      simp only [Functor.comp_obj, Functor.comp_map, Iso.symm_hom, asIso_inv]
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (adj.unit.naturality (G.map (r.map f))).symm)
  haveI : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) := preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ r
