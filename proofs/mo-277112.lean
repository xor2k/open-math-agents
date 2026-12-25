import OMAStatements.S_mo_277112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277112.main := by
  intro R _ _ x
  constructor
  · intro hx p hp hxp
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hxp hx
  · intro h
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    have hmem : y ∈ sInf (minimalPrimes R) := by
      rw [Submodule.mem_sInf]
      intro p hp
      have hprime : Ideal.IsPrime p := hp.1.1
      have h0 : y * x ∈ p := by rw [hy]; exact p.zero_mem
      exact (hprime.mem_or_mem h0).resolve_right (h p hp)
    have hs : sInf (minimalPrimes R) = nilradical R := Ideal.sInf_minimalPrimes
    rw [hs, nilradical_eq_zero] at hmem
    simpa using hmem
