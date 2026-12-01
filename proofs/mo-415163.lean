import OMAStatements.S_mo_415163

open Finset (mul_sum sum_congr mem_range mem_Icc sum_nbij')
open OMA.S_mo_415163

-- adapted from `gbinom_eq` in proofs/oeis-a181198.lean
private theorem falling_shift {F : Type*} [Field F] (x : F) (n : ℕ) :
    falling (x - 1 + n) n = rising x n := by
  unfold falling rising
  rw [descPochhammer_eval_eq_ascPochhammer]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  intro F _ x y A B
  classical
  simp only [coefficient, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  refine sum_congr rfl (fun j' hj' => ?_)
  refine sum_congr rfl (fun i hi => ?_)
  refine sum_congr rfl (fun r hr => ?_)
  simp only [mem_range] at hj hj' hi hr
  -- Reflect the innermost index about the endpoints of the two ranges.
  refine sum_nbij' (fun k => j + j' - k) (fun k => j + j' - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range, mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range] at hk
    omega
  · intro k hk
    simp only [mem_Icc] at hk
    omega
  · intro k hk
    simp only [mem_range] at hk
    have hfirst : j - i + (j' - r) + r + i = j + j' := by omega
    have hsecond : A + B - (j + j' - k) = k + (B - j') + (A - j) := by omega
    have hdegree : j + j' + (B - j') + (A - j) + 1 = A + B + 1 := by omega
    have hsign : (-1 : F) ^ k = (-1 : F) ^ (j + j') * (-1 : F) ^ (j + j' - k) := by
      calc
        (-1 : F) ^ k = (-1 : F) ^ k * ((-1 : F) * (-1)) ^ (j + j' - k) := by simp
        _ = _ := by
          rw [mul_pow, ← mul_assoc, ← pow_add, show k + (j + j' - k) = j + j' by omega]
    have hrising :
        falling (x + y + (↑(j + j' - k) : F)) (j + j' - k) =
          rising (x + y + 1) (j + j' - k) := by
      simpa only [add_sub_cancel_right] using falling_shift (x + y + 1) (j + j' - k)
    simp only [summand, hfirst, hsecond, hdegree, hsign, generalizedChoose,
      falling_shift, hrising, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring_nf
