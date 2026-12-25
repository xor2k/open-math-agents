import OMAStatements.S_mo_315741
import Mathlib

open OMA.S_mo_315741

theorem OMA.solution : type_of% @OMA.S_mo_315741.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Trivial intersection of p-primary and q-primary torsion for distinct primes
    intro A _ p q hp hq hpq
    ext x
    constructor
    · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      have hcop : Nat.Coprime (p ^ k1) (q ^ k2) :=
        ((Nat.coprime_primes hp hq).mpr hpq).pow k1 k2
      have hd1 : addOrderOf x ∣ p ^ k1 := addOrderOf_dvd_of_nsmul_eq_zero hk1
      have hd2 : addOrderOf x ∣ q ^ k2 := addOrderOf_dvd_of_nsmul_eq_zero hk2
      have hd_gcd : addOrderOf x ∣ Nat.gcd (p ^ k1) (q ^ k2) := Nat.dvd_gcd hd1 hd2
      rw [hcop.gcd_eq_one] at hd_gcd
      have h1 : addOrderOf x = 1 := Nat.dvd_one.mp hd_gcd
      have hx0 : x = 0 := by rw [← one_nsmul x, ← h1, addOrderOf_nsmul_eq_zero]
      rw [hx0]; exact AddSubgroup.zero_mem ⊥
    · rintro rfl
      exact ⟨(pTors A p).zero_mem, (pTors A q).zero_mem⟩
  · -- (2) Elements of order p^k lie in pTors A p
    intro A _ p k x hord
    exact ⟨k, by rw [← hord, addOrderOf_nsmul_eq_zero]⟩
  · -- (3) Free rank agreement Omega_d^{spin} = ko_d for d <= 7
    intro d hd
    fin_cases d <;> simp_all [spinFreeRank, koFreeRank]
  · -- (4) Divergence at d = 8
    refine ⟨?_, rfl, rfl⟩
    simp [spinFreeRank, koFreeRank]
  · -- (5) Bott 8-periodicity arithmetic
    intro d
    exact ⟨by omega, by omega⟩
