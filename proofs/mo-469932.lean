import OMAStatements.S_mo_469932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469932.main := by
  intro K H ι _ _ _ L _ _ loc Sf Sg hle
  dsimp only
  let Self : Submodule K H := ⨅ v : ι, (Sf v).comap (loc v)
  let Selg : Submodule K H := ⨅ v : ι, (Sg v).comap (loc v)
  let q : H →ₗ[K] (∀ v : ι, L v ⧸ Sg v) :=
    { toFun := fun h v ↦ Submodule.Quotient.mk (loc v h)
      map_add' := fun x y ↦ by funext v; simp
      map_smul' := fun c x ↦ by funext v; simp }
  have hsub : Self ≤ Selg :=
    iInf_mono fun v ↦ Submodule.comap_mono (hle v)
  have hker : Selg = LinearMap.ker q := by
    ext h
    simp only [Selg, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, funext_iff,
      Pi.zero_apply, q, LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero]
  refine ⟨hsub, fun heq ↦ ?_, hker, ?_⟩
  · simp only [heq]
  · intro _ _ _
    have hrk : Module.finrank K (LinearMap.range q) + Module.finrank K (LinearMap.ker q) =
        Module.finrank K H := LinearMap.finrank_range_add_finrank_ker q
    have hrk' : Module.finrank K Selg + Module.finrank K (LinearMap.range q) =
        Module.finrank K H := by rw [hker, add_comm]; exact hrk
    refine ⟨hrk', ?_⟩
    have hrange_le : Module.finrank K (LinearMap.range q) ≤
        Module.finrank K (∀ v : ι, L v ⧸ Sg v) := Submodule.finrank_le _
    have hprod : Module.finrank K (∀ v : ι, L v ⧸ Sg v) =
        ∑ v : ι, Module.finrank K (L v ⧸ Sg v) := Module.finrank_pi_fintype K
    have hquot : ∑ v : ι, Module.finrank K (L v ⧸ Sg v) =
        ∑ v : ι, (Module.finrank K (L v) - Module.finrank K (Sg v)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hq := Submodule.finrank_quotient_add_finrank (Sg v)
      omega
    change Module.finrank K H ≤ Module.finrank K Selg + ∑ v : ι, (Module.finrank K (L v) - Module.finrank K (Sg v))
    omega
