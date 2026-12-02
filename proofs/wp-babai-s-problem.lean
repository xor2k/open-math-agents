import OMAStatements.S_wp_babai_s_problem
import Mathlib

namespace OMA.BabaiHelper
open OMA.S_wp_babai_s_problem

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 200 in
theorem aux : ∀ (S T : Finset (Fin 5)), 0 ∉ S → 0 ∉ T → symmetric S → symmetric T →
    ∀ (f : Fin 5 ≃ Fin 5), (∀ (x y : Fin 5), y - x ∈ S ↔ f y - f x ∈ T) →
      ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  decide +kernel

end OMA.BabaiHelper

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  exact OMA.BabaiHelper.aux S T hS hT sS sT f hf
