import OMAStatements.S_mo_508077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508077.main := by
  intro E F _ _ A B hA hB hA1 hB1 p hp
  have key : OMA.S_mo_508077.twist A B p = B.symm (A.symm (B (A p))) := rfl
  rw [key] at hp
  constructor
  · by_contra h
    have h1 : 1 ≤ ‖p.1‖ := not_lt.mp h
    apply hp
    have h2 : A (B p) = B p := hA1 _ (by rw [hB]; exact h1)
    rw [hA1 p h1, B.symm_apply_eq, A.symm_apply_eq, h2]
  · by_contra h
    have h1 : 1 ≤ ‖p.2‖ := not_lt.mp h
    apply hp
    have h2 : B (A p) = A p := hB1 _ (by rw [hA]; exact h1)
    rw [h2, A.symm_apply_apply, B.symm_apply_eq, hB1 p h1]
