import OMAStatements.S_mo_335201
import Mathlib

open OMA.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B inst s d₀ d₁ ba bb hd0 hd1 hs hid a b
  have h := hid (d₀ a) b
  simp only [hs, hd0, hd1] at h
  exact add_left_cancel (h.symm.trans (add_zero (ba a b)).symm)
