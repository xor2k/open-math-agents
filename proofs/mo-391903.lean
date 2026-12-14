import OMAStatements.S_mo_391903
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_391903

theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  have h (z : A) : commLeftJMul x y z = (x * y - y * x) * z - z * (x * y - y * x) := by
    unfold commLeftJMul leftJMul jMul
    noncomm_ring
  refine ⟨h, ?_⟩
  intro u v
  rw [h, h, h]
  unfold jMul
  noncomm_ring
