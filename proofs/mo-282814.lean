import OMAStatements.S_mo_282814
open OMA.S_mo_282814

theorem OMA.solution : type_of% @OMA.S_mo_282814.main := by
  intro k G Γ _ _ _ A a b h _
  classical
  let f : A →ₗ[k] b.invariants :=
    (∑ γ : Γ, b γ).codRestrict b.invariants (fun v => by
      simp only [LinearMap.sum_apply]
      change ∀ δ : Γ, b δ (∑ γ : Γ, b γ v) = ∑ γ : Γ, b γ v
      intro δ
      rw [map_sum]
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft δ) (fun γ : Γ => b γ v))
  let N : Rep.res (fixedGroup a).subtype A ⟶ fixedRep A a b h := by
    apply Rep.ofHom
    refine ⟨f, ?_⟩
    intro g
    ext v
    change (∑ γ : Γ, b γ) (A.ρ g.val v) =
      A.ρ g.val ((∑ γ : Γ, b γ) v)
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [h, g.2 γ]
  exact ⟨N, fun v => by change (∑ γ : Γ, b γ) v = _; simp,
    fun n => groupCohomology.map (fixedGroup a).subtype N n, fun _ => rfl⟩
