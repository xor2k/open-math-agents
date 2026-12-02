import OMAReductions.R_oeis_a121111_R1
import Mathlib

open OMA.S_oeis_a121111

set_option maxRecDepth 4096 in
/-- The eleventh digit-product iterate is a single digit for every input from 0 to 300. -/
private theorem finiteRange : ∀ n : Fin 301, dp^[11] n.val < 10 := by
  decide

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  exact finiteRange ⟨n, Nat.lt_succ_of_le hn⟩
