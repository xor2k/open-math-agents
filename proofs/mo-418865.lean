import OMAStatements.S_mo_418865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418865.main := by
  intro U V Q _ _ _ _ _ _ _ _ d e hk hr
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker d
  have h2 := LinearMap.finrank_range_add_finrank_ker e
  rw [hr] at h1
  omega
