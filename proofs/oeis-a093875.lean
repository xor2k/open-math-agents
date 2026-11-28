import OMAStatements.S_oeis_a093875
import Mathlib

namespace OMA.P_oeis_a093875

open OMA.S_oeis_a093875

theorem key (n : ℕ) (hn : 0 < n) : a (2 * n + 1) = a (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
  have h2 : 2 * (m + 1) = (2 * m) + 2 := by ring
  have e1 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
  have e2 : (2 * m + 2) / 2 = m + 1 := by omega
  have p1 : ¬ (2 * m + 1 + 2) % 2 = 0 := by omega
  have p2 : (2 * m + 2) % 2 = 0 := by omega
  unfold a
  rw [h1, h2, kepler, kepler, if_neg p1, if_pos p2, e1, e2]

end OMA.P_oeis_a093875

theorem OMA.solution : type_of% @OMA.S_oeis_a093875.main := OMA.P_oeis_a093875.key
