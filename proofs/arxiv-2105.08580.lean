import OMAStatements.S_arxiv_2105_08580
import Mathlib

open OMA.S_arxiv_2105_08580 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro e he
  have hH : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by decide
  rw [hH, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx hd
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have := Int.le_of_dvd (by norm_num) ((dvd_neg).mpr hd); omega
  · have := Int.le_of_dvd (by norm_num) ((dvd_neg).mpr hd); omega
  · have := Int.le_of_dvd (by norm_num) hd; omega
  · have := Int.le_of_dvd (by norm_num) hd; omega
  · have := Int.le_of_dvd (by norm_num) hd; omega
