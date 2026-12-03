import OMAStatements.S_mo_145263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq h3 hpq hgap
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, p + q = 2 * m := ⟨(p+q)/2, by omega⟩
  have hm1 : p < m := by omega
  have hm2 : m < q := by omega
  have hnp := hgap m hm1 hm2
  have hm0 : m ≠ 0 := by omega
  have hm1' : m ≠ 1 := by omega
  rw [hm, ← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_mul (by norm_num) hm0,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  have h1 : 0 < ArithmeticFunction.cardFactors m := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (by omega)
  have h2 : ArithmeticFunction.cardFactors m ≠ 1 := fun h => hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.1 h)
  omega
