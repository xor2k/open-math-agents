import OMAStatements.S_oeis_a261931
import Mathlib

namespace OMA.S_oeis_a261931

lemma len_build (k : ℕ) : (build k).length = 2 * k + 2 := by
  induction k with
  | zero => simp [build]
  | succ k ih => simp [build, step, ih]; omega

end OMA.S_oeis_a261931

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : 2 * (k + 1) / 2 = k + 1 := by omega
  simp only [OMA.S_oeis_a261931.a261931, h, OMA.S_oeis_a261931.build, OMA.S_oeis_a261931.step]
  have hl := OMA.S_oeis_a261931.len_build k
  rw [List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have h0 : 2 * (k + 1) - (2 * k + 2) = 0 := by omega
  simp [hl, h0]
