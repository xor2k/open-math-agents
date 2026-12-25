import OMAStatements.S_mo_328053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328053.main := by
  intro I V _ L x hloc hunit
  constructor
  · rintro ⟨S, hS⟩
    choose d hd hdx using hloc
    refine ⟨∏ i ∈ S, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), fun i => ?_⟩
    by_cases hi : i ∈ S
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d hi
      rw [hk, mul_comm, mul_smul]
      exact (L i).nsmul_mem (hdx i) k
    · exact (L i).nsmul_mem (hS i hi) _
  · rintro ⟨n, hn, h⟩
    obtain ⟨S, hS⟩ := hunit n hn
    exact ⟨S, fun i hi => hS i hi (h i)⟩
