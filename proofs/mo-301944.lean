import OMAStatements.S_mo_301944
import Mathlib

open OMA.S_mo_301944

theorem OMA.solution : type_of% @OMA.S_mo_301944.main := by
  refine ⟨?_, ?_⟩
  · intro g dG dZ r _ _; exact ⟨by ring, by ring, by ring⟩
  · intro K V _ _ _ _
    refine ⟨fun x => sub_self _, fun x y => by unfold cotSymp; ring, fun ⟨v, f⟩ h => ?_, ?_⟩
    · apply Prod.ext
      · let b := Module.finBasis K V
        have hcoord : ∀ i, b.repr v i = 0 := fun i => by
          have := h (0, b.coord i)
          unfold cotSymp at this
          simpa using this
        have hrepr : b.repr v = 0 := by ext i; exact hcoord i
        exact b.repr.injective (hrepr.trans (map_zero b.repr).symm)
      · apply LinearMap.ext; intro w
        have := h (w, 0)
        unfold cotSymp at this
        simpa using this
    · rw [Module.finrank_prod, Subspace.dual_finrank_eq]; omega
