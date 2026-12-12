import OMAStatements.S_mo_492167
import Mathlib.Tactic.NoncommRing

theorem OMA.solution : type_of% @OMA.S_mo_492167.main := by
  intro A _ x y z
  unfold OMA.S_mo_492167.comm
  exact ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring,
    by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
