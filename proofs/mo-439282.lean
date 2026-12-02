import OMAStatements.S_mo_439282
import Mathlib

open Finset OMA.S_mo_439282

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ h N a b
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_choose_succ_nsmul (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) n,
      Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, h, smul_add, Finset.sum_add_distrib, Function.iterate_succ_apply']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : n + 1 - i = n - i + 1 := by have := Finset.mem_range.1 hi; omega
    rw [this, Function.iterate_succ_apply']

