import OMAStatements.S_mo_505969
import Mathlib

namespace OMA.P_mo_505969

open OMA.S_mo_505969

lemma sum_two_mul (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, 2 * j = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp [Finset.mem_Icc]; omega
    have hnm : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnm, ih]
    ring

end OMA.P_mo_505969

open OMA.P_mo_505969 OMA.S_mo_505969 in
theorem OMA.solution : type_of% @OMA.S_mo_505969.main := by
  intro k
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    sum_two_mul k⟩
