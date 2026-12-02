import OMAStatements.S_mo_398253
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := by
  intro F _ V _ _ _ k α hAlt hdim
  obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := V)).mp
    (by omega : 0 < Module.finrank F V)
  let f : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => α i u)
  have hrange : Module.finrank F f.range ≤ k := by
    simpa [Module.finrank_pi] using Submodule.finrank_le f.range
  have hker : 2 ≤ Module.finrank F f.ker := by
    have h := f.finrank_range_add_finrank_ker
    omega
  let U := Submodule.span F ({u} : Set V)
  have hU : Module.finrank F U = 1 := finrank_span_singleton hu
  have hnle : ¬ f.ker ≤ U := by
    intro h
    have hle := Submodule.finrank_mono h
    omega
  obtain ⟨v, hv, hvU⟩ := SetLike.not_le_iff_exists.mp hnle
  refine ⟨U ⊔ Submodule.span F {v}, ?_, ?_⟩
  · rw [Submodule.finrank_sup_span_singleton hvU, hU]
  · intro i x hx y hy
    have huv : α i u v = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    have hvu : α i v u = 0 := (LinearMap.IsAlt.eq_iff (hAlt i)).mp huv
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    simp [map_add, map_smul, huv, hvu, hAlt]
