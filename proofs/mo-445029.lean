import OMAStatements.S_mo_445029
import Mathlib

open scoped BigOperators ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_445029.main := by
  intro G _ _ E _ _ π v
  have hm : ∀ (a b : G) (u : E), π (a * b) u = π a (π b u) := by
    intro a b u
    rw [map_mul]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x w
    have h : π x v = π g (π (g⁻¹ * x) v) := by
      rw [← hm, mul_inv_cancel_left]
    rw [h, LinearIsometryEquiv.inner_map_map]
  · intro H hH x h hh w
    rw [hm, hH h hh]
  · intro f g
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_mulLeft, inv_mul_cancel_left, hm, map_smul]
  · intro f w
    rw [sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_smul_left]
