import OMAStatements.S_mo_407973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407973.main := by
  intro A _ s d a hs hds hd hdd hsa hmc x
  have hda : d a = -(a * a) := eq_neg_of_add_eq_zero_left hmc
  simp only [map_add, map_sub, map_mul, hd, hdd, hds, hs, hsa, hda]
  noncomm_ring
