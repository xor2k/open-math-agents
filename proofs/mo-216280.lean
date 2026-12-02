import OMAStatements.S_mo_216280
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_216280

/-- Completing the square gives the minimizing parameters on the four lines. -/
theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num [Set.mem_Icc], ?_⟩
    intro s
    norm_num [normSq]
    nlinarith only [sq_nonneg (s - 1 / 2)]
  · refine ⟨2 / 5, by norm_num [Set.mem_Icc], ?_⟩
    intro s
    norm_num [normSq]
    nlinarith only [sq_nonneg (s - 2 / 5)]
  · refine ⟨3 / 5, by norm_num [Set.mem_Icc], ?_⟩
    intro s
    norm_num [normSq]
    nlinarith only [sq_nonneg (s - 3 / 5)]
  · rintro ⟨t, ht, hmin⟩
    have hlt : t - 3 / 2 < 0 := by linarith [ht.2]
    have h := hmin (3 / 2)
    norm_num [normSq] at h
    nlinarith only [h, sq_pos_of_neg hlt]
  · norm_num [Matrix.det_fin_two_of]
