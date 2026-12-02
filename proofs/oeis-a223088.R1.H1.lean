import OMAReductions.R_oeis_a223088_R1
import Mathlib

open OMA.S_oeis_a223088

set_option maxRecDepth 4096 in
private theorem no_return : a 1 ∉ List.iterate f (f 82) 299 := by
  decide

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn h₂ heq
  have hoffset : n - 1 = (n - 2).succ := by omega
  have hterm : a n = f^[n - 2] (f 82) := by
    rw [a, hoffset, Function.iterate_succ_apply]
  exact no_return (List.mem_iterate.mpr ⟨n - 2, by omega, heq.symm.trans hterm⟩)
