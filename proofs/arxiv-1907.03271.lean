import OMAStatements.S_arxiv_1907_03271
import Mathlib

open OMA.S_arxiv_1907_03271

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha _hb _hc _hd _he _hf _hg hh
  have h_id : 12 * titsThree a b c d e f g h =
      24 * (a * h) +
      3 * (2 * (a - h) + e + f + g - b - c - d) ^ 2 +
      (e + f + g - b - c - d) ^ 2 +
      (2 * (b - c) + g - f) ^ 2 + 3 * (g - f) ^ 2 +
      (2 * (c - d) + f - e) ^ 2 + 3 * (f - e) ^ 2 +
      (2 * (d - b) + e - g) ^ 2 + 3 * (e - g) ^ 2 := by
    unfold titsThree
    ring
  have h12 : 0 ≤ 12 * titsThree a b c d e f g h := by
    rw [h_id]
    positivity
  omega
