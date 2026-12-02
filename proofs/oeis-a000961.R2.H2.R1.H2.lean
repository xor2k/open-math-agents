import OMAReductions.R_oeis_a000961_R2_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T hT
  clear hT
  induction T using Finset.induction_on with
  | empty => simp
  | insert r T hr ih =>
    intro hall
    have hT : ∀ q ∈ T, q.Prime ∧ Odd q := fun q hq => hall q (mem_insert_of_mem hq)
    have hprod : (∏ q ∈ T, ((q : ℤ) - 1)) ≤ ∏ q ∈ T, (q : ℤ) := by
      apply prod_le_prod
      · intro q hq
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (hT q hq).1.one_le
        exact sub_nonneg.mpr hq1
      · intro q _
        exact sub_le_self _ zero_le_one
    have hscaled := mul_le_mul_of_nonneg_left (ih hT) (Int.natCast_nonneg r)
    rw [mul_add] at hscaled
    -- This deletion-sum identity also appears in @ehsanmok's proof of oeis-a000961.R2.H1.
    simp only [prod_insert hr, OMA.R_oeis_a000961_R2.deletion_sum_insert T r hr, sub_mul, one_mul]
    linarith only [hscaled, hprod]
