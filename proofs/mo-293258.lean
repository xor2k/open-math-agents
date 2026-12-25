import OMAStatements.S_mo_293258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293258.main := by
  intro G X _ _ _ _ H hH
  have hsub : ∀ g : G, ∀ x ∈ H,
      (fun y ↦ g • y) '' connectedComponentIn H x ⊆ connectedComponentIn H (g • x) :=
    fun g x hx ↦ by
      have hconn : IsPreconnected ((fun y ↦ g • y) '' connectedComponentIn H x) :=
        (isPreconnected_connectedComponentIn).image _ (continuous_const_smul g).continuousOn
      have hmem : g • x ∈ (fun y ↦ g • y) '' connectedComponentIn H x :=
        ⟨x, mem_connectedComponentIn hx, rfl⟩
      have hinH : (fun y ↦ g • y) '' connectedComponentIn H x ⊆ H := by
        rintro _ ⟨y, hy, rfl⟩
        exact hH g y (connectedComponentIn_subset H x hy)
      exact hconn.subset_connectedComponentIn hmem hinH
  refine ⟨fun g x hx ↦ ?_, fun x hx hfin ↦ ?_⟩
  · have heq : (fun y ↦ g • y) '' connectedComponentIn H x = connectedComponentIn H (g • x) := by
      refine Set.Subset.antisymm (hsub g x hx) ?_
      intro z hz
      have hgx : g • x ∈ H := hH g x hx
      have hinv := hsub g⁻¹ (g • x) hgx ⟨z, hz, rfl⟩
      rw [inv_smul_smul] at hinv
      exact ⟨g⁻¹ • z, hinv, smul_inv_smul g z⟩
    exact ⟨heq, heq.symm ▸ connectedComponentIn_subset H (g • x)⟩
  · constructor
    · have e := MulAction.orbitEquivQuotientStabilizer G x
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
    · rintro _ ⟨g, rfl⟩
      exact hH g x hx
