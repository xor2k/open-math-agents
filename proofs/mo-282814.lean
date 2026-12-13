import OMAStatements.S_mo_282814

namespace OMA.S_mo_282814.Helper
end OMA.S_mo_282814.Helper

open OMA.S_mo_282814 in
theorem OMA.solution : type_of% @OMA.S_mo_282814.main := by
  intro k G Γ _ _ _ A a b h _
  let L : A →ₗ[k] b.invariants :=
    { toFun := fun v => ⟨∑ γ : Γ, b γ v, fun δ => by
        rw [map_sum]
        simp_rw [← Module.End.mul_apply, ← map_mul]
        exact Fintype.sum_bijective (δ * ·) (Group.mulLeft_bijective δ) _ _ (fun _ => rfl)⟩
      map_add' := fun x y => by ext; simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by ext; simp [Finset.smul_sum] }
  refine ⟨Rep.ofHom { toLinearMap := L, isIntertwining' := ?_ }, ?_, ?_⟩
  · intro g
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ∑ γ : Γ, b γ (A.ρ g.1 v) = A.ρ g.1 (∑ γ : Γ, b γ v)
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [h, g.2 γ]
  · intro v; rfl
  · exact ⟨fun n => groupCohomology.map (fixedGroup a).subtype _ n, fun n => rfl⟩
