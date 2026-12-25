import OMAStatements.S_mo_290295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290295.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ x y z
    simp only [OMA.S_mo_290295.hochB1Lift, OMA.S_mo_290295.hochB1]
    noncomm_ring
  · intro R A _ _ _ x y
    simp only [OMA.S_mo_290295.hochB1]
    rw [mul_comm, sub_self]
  · intro R A B _ _ _ _ _ f x y
    simp only [OMA.S_mo_290295.hochB1, map_sub, map_mul]
  · intro M Phi Psi F muP muQ h a b c m1 m2 x
    rw [h, h]
