import OMAStatements.S_mo_191148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191148.main := by
  intro K V _ _ _ _ e₁ e₂ h1 h2
  have h1a : ∀ v : V, e₁ (e₁ v) = e₁ v := fun v ↦ congrArg (fun f : V →ₗ[K] V ↦ f v) h1
  have h2a : ∀ v : V, e₂ (e₂ v) = e₂ v := fun v ↦ congrArg (fun f : V →ₗ[K] V ↦ f v) h2
  have hcompl : IsCompl (LinearMap.range e₁) (LinearMap.ker e₁) := by
    constructor
    · rw [disjoint_iff]; ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨w, rfl⟩, hk⟩; rw [← h1a w, hk]
      · rintro rfl; exact ⟨⟨0, map_zero e₁⟩, map_zero e₁⟩
    · rw [codisjoint_iff]; ext v
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top, iff_true]
      refine ⟨e₁ v, ⟨v, rfl⟩, v - e₁ v, ?_, add_sub_cancel _ _⟩
      rw [map_sub, h1a v, sub_self]
  refine ⟨⟨hcompl, Submodule.finrank_add_eq_of_isCompl hcompl, ?_⟩, fun hcomm ↦ ?_⟩
  · rintro _ ⟨w, rfl⟩; exact h1a w
  · have hca : ∀ v : V, e₁ (e₂ v) = e₂ (e₁ v) := fun v ↦ congrArg (fun f : V →ₗ[K] V ↦ f v) hcomm
    refine ⟨?_, ?_, ?_⟩
    · ext v; change e₁ (e₂ (e₁ (e₂ v))) = e₁ (e₂ v)
      rw [hca (e₁ (e₂ v)), h1a (e₂ v), ← hca (e₂ v), h2a v]
    · ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨⟨e₂ w, rfl⟩, ⟨e₁ w, (hca w).symm⟩⟩
      · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, hw₂⟩⟩
        refine ⟨e₁ w₁, ?_⟩
        change e₁ (e₂ (e₁ w₁)) = e₁ w₁
        rw [← hw₂, h2a w₂, hw₂, h1a w₁]
    · rw [add_comm]
      exact Submodule.finrank_sup_add_finrank_inf_eq _ _
