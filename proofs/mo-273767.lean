import OMAStatements.S_mo_273767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273767.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ f g h
    have key : ∀ a : A, f a = 0 → (2 : ℤ) • a = 0 := by
      intro a ha
      rw [← h a, ha, map_zero]
    refine ⟨key, ?_⟩
    intro ι v hv
    rw [linearIndependent_iff'] at hv ⊢
    intro s c hc i hi
    have h1 : f (∑ j ∈ s, c j • v j) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl (fun j _ => map_zsmul f (c j) (v j))
    have h2 := key _ h1
    rw [Finset.smul_sum] at h2
    have h3 := hv s (fun j => 2 * c j) (by
      rw [← h2]
      exact Finset.sum_congr rfl (fun j _ => mul_smul 2 (c j) (v j))) i hi
    have h4 : 2 * c i = 0 := h3
    omega
  · intro a r k h hk
    dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro m hm
    exact ⟨by omega, by omega⟩
