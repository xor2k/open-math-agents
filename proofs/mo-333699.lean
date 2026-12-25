import OMAStatements.S_mo_333699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333699.main := by
  intro K V _ _ _ N hN2
  have hle : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨v, rfl⟩
    change N (N v) = 0
    exact congrArg (fun f : V →ₗ[K] V ↦ f v) hN2
  refine ⟨⟨hle, fun _ hv ↦ hv, fun v ↦ ⟨v, rfl⟩⟩, ⟨N.quotKerEquivRange⟩, fun hfin ↦ ?_, ?_⟩
  · have hrk := LinearMap.finrank_range_add_finrank_ker N
    have hmon := Submodule.finrank_mono hle
    exact ⟨hrk, by omega⟩
  · intro W₁ W₀ _ hW0ker hNW1 hsurj hkerW0
    constructor
    · ext w
      constructor
      · exact hsurj w
      · rintro ⟨v, rfl⟩; exact hNW1 v
    · ext v
      exact ⟨hW0ker v, hkerW0 v⟩
