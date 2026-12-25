import OMAStatements.S_mo_227495
import Mathlib

namespace OMA_Helpers
open IsLocalRing

theorem gens (P : Type) [CommRing P] [IsNoetherianRing P] [IsLocalRing P]
    (J : Ideal P) (V : Type) [AddCommGroup V] [Module (ResidueField P) V]
    [Module.Finite (ResidueField P) V] (ob : J →ₛₗ[residue P] V)
    (h : ∀ x : J, ob x = 0 → (x : P) ∈ maximalIdeal P * J) :
    Submodule.spanFinrank J ≤ Module.finrank (ResidueField P) V := by
  rw [IsLocalRing.spanFinrank_eq_finrank_quotient J (IsNoetherian.noetherian J)]
  have hk : maximalIdeal P • (⊤ : Submodule P J) ≤ LinearMap.ker ob := by
    rw [Submodule.smul_le]
    intro r hr x _
    rw [LinearMap.mem_ker, map_smulₛₗ, (residue_eq_zero_iff r).mpr hr, zero_smul]
  let g := (maximalIdeal P • (⊤ : Submodule P J)).liftQ ob hk
  letI : Module (ResidueField P) (J ⧸ maximalIdeal P • (⊤ : Submodule P J)) :=
    inferInstanceAs (Module (P ⧸ maximalIdeal P) _)
  let f : (J ⧸ maximalIdeal P • (⊤ : Submodule P J)) →ₗ[ResidueField P] V :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro r x
        obtain ⟨r, rfl⟩ := residue_surjective r
        exact g.map_smulₛₗ r x }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx' : ob x = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 := h x hx'
    have h2 : Submodule.map J.subtype (maximalIdeal P • (⊤ : Submodule P J))
        = maximalIdeal P * J := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul]
    rw [← h2] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    rwa [← Subtype.ext hxy]
  have key : Module.finrank (ResidueField P) (J ⧸ maximalIdeal P • (⊤ : Submodule P J))
      ≤ Module.finrank (ResidueField P) V :=
    LinearMap.finrank_le_finrank_of_injective hf
  exact key

end OMA_Helpers

open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_227495.main := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ J hJ V _ _ _ ob h
    have h1 := OMA_Helpers.gens P J V ob h
    have h2 : ringKrullDim P ≤ ringKrullDim (P ⧸ J) + Module.finrank (ResidueField P) V := by
      refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
        (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])).trans ?_
      gcongr
    refine ⟨h1, h2, fun h0 dS e => e ▸ h2, fun h0 => ?_⟩
    exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian J)).mp (by omega)
  · intro P _ _ _ x hx hm
    exact ringKrullDim_quotSMulTop_succ_eq_ringKrullDim_of_mem_jacobson hx
      (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
