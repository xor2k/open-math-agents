import OMAReductions.R_oeis_a141832_R1
import Mathlib

open OMA.S_oeis_a141832

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a141832_R1.H1 := by
  intro n hn₂ hn₁₅₀
  -- The two finite types enumerate the denominators and their possible numerators.
  have checked : ∀ d : Fin 151, 2 ≤ (d : ℕ) →
      ∃ k : Fin (d : ℕ), 1 ≤ (k : ℕ) ∧ Nat.Coprime (k : ℕ) (d : ℕ) ∧
        (quots (d : ℕ) (k : ℕ)).foldr max 0 ≤ 5 := by
    decide
  obtain ⟨k, hk, hcoprime, hquots⟩ := checked ⟨n, Nat.lt_succ_of_le hn₁₅₀⟩ hn₂
  exact ⟨k.val, hk, k.isLt, hcoprime, hquots⟩
