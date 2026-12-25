import OMAStatements.S_mo_436688
import Mathlib

open OMA.S_mo_436688 in
theorem OMA.solution : type_of% @OMA.S_mo_436688.main := by
  intro R M N _ _ _ _ _ d1 d2 e1 e2 f h _ _
  have h' : ∀ x, d1 (d2 x) = d2 (d1 x) := fun x => LinearMap.congr_fun h x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp [dr0, dr1, h']
  · refine LinearMap.ext fun x => ?_
    simp [sp0, sp1, h']
  · refine LinearMap.ext fun x => ?_
    simp [phi1, psi1]
  · refine LinearMap.ext fun x => ?_
    simp [phi1, psi1]
  · refine LinearMap.ext fun x => ?_
    simp [phi1, dr0, sp0]
  · refine LinearMap.ext fun x => ?_
    simp [phi1, sp1, dr1, sub_eq_add_neg, add_comm]
  · refine LinearMap.ext fun x => ?_
    simp [phi1]
