import OMAReductions.R_oeis_a007675_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a007675_R2.H1 := by
  intro q hq hq_le p hp hp_lt
  -- The bounded divisibility check is adapted from `finite_check` in reductions/oeis-a007675.R2.lean.
  exact OMA.R_oeis_a007675_R2.finite_check
    q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), hq⟩)
    p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩)
