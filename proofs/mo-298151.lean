import OMAStatements.S_mo_298151
import Mathlib

open OMA.S_mo_298151

theorem OMA.solution : type_of% @OMA.S_mo_298151.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Unique prime multiset factorization (Milnor-type uniqueness)
    intro n hn
    refine ⟨(Nat.primeFactorsList n : Multiset ℕ), ?_, ?_, ?_⟩
    · intro p hp
      exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hp)
    · rw [Multiset.prod_coe]
      exact Nat.prod_primeFactorsList (by omega)
    · intro Q hQp hQprod
      have hl : (Q.toList : Multiset ℕ) = Q := Multiset.coe_toList Q
      rw [← hl] at hQp hQprod ⊢
      have hprod : Q.toList.prod = n := by rwa [Multiset.prod_coe] at hQprod
      have hperm := Nat.primeFactorsList_unique hprod
        (fun q hq => hQp q (Multiset.mem_coe.mpr hq))
      exact Multiset.coe_eq_coe.mpr hperm
  · -- (2) Permutation invariance of length, sum, and product
    intro α P Q hperm
    exact ⟨hperm.length_eq,
      fun f => (hperm.map f).sum_eq,
      fun g => (hperm.map g).prod_eq⟩
  · -- (3) Euler characteristic sum = 0
    intro k χ hχ
    exact Finset.sum_eq_zero fun i _ => hχ i
  · -- (4) S^3 identity law for b_1 and |pi_1|
    intro b
    simp
