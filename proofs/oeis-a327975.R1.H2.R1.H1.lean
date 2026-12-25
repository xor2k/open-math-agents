import OMAReductions.R_oeis_a327975_R1_H2_R1

open OMA.S_oeis_a327975

theorem OMA.solution : OMA.R_oeis_a327975_R1_H2_R1.H1 := by
  intro B hlo hhi
  -- Read 2209 → 94 → 49 → 14 → 9 → 6 → 5 backwards until the first exit.
  suffices ∃ m k L : ℕ, L ≤ B ∧ B < m ∧ m ≤ L^2 / 4 ∧ k ≤ L+1 ∧
      arithDeriv^[k] m = 5 ∧ ∀ i : Fin k, arithDeriv^[i.val+1] m ≤ L by
    obtain ⟨m, k, L, hL, hm, hs, hk, he, hi⟩ := this
    exact ⟨m, hs.trans (Nat.div_le_div_right (Nat.pow_le_pow_left hL 2)), hm,
      fun p _ => OMA.R_oeis_a327975_R1.sieve he p, k, by omega, he,
      fun i h => (hi ⟨i, h⟩).trans hL⟩
  by_cases h6 : B < 6
  · exact ⟨6, 1, 5, hlo, h6, by decide +kernel⟩
  by_cases h9 : B < 9
  · exact ⟨9, 2, 6, by omega, h9, by decide +kernel⟩
  by_cases h14 : B < 14
  · exact ⟨14, 3, 9, by omega, h14, by decide +kernel⟩
  by_cases h49 : B < 49
  · exact ⟨49, 4, 14, by omega, h49, by decide +kernel⟩
  by_cases h94 : B < 94
  · exact ⟨94, 5, 49, by omega, h94, by decide +kernel⟩
  exact ⟨2209, 6, 94, by omega, by omega, by decide +kernel⟩
