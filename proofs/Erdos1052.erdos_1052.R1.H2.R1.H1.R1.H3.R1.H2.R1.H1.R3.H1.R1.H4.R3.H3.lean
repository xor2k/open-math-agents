import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3
import Mathlib

/-!
# Evenness and dyadic divisibility of unitary perfect numbers

The evenness lemma and the unitary-divisor product formula come from
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3.H3 := by
  intro n hn
  refine ⟨even_iff_two_dvd.mpr (two_dvd_of_isUnitaryPerfect hn), ?_⟩
  rw [← prod_eq_two_mul hn, ← Finset.prod_const]
  refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  intro p hp
  obtain ⟨hp_ne_two, hp_factor⟩ := Finset.mem_erase.mp hp
  have hp_odd := (Nat.prime_of_mem_primeFactors hp_factor).odd_of_ne_two hp_ne_two
  rw [add_comm, ← even_iff_two_dvd]
  exact hp_odd.pow.add_one
