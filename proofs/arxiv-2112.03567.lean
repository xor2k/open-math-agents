import OMAStatements.S_arxiv_2112_03567
import Mathlib

open OMA.S_arxiv_2112_03567

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_03567.main := by
  intro β _ j k hj _
  unfold Irrational
  simp only [Set.mem_range]
  constructor
  · intro h hpi
    obtain ⟨q, hq⟩ := hpi
    apply h
    refine ⟨(j : ℚ) * q + (k : ℚ), ?_⟩
    push_cast
    rw [hq]
  · intro h hexp
    obtain ⟨q, hq⟩ := hexp
    apply h
    refine ⟨(q - (k : ℚ)) / (j : ℚ), ?_⟩
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [div_eq_iff hj0, hq]
    ring
