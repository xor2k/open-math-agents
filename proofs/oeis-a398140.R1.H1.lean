import OMAReductions.R_oeis_a398140_R1
import Mathlib

/-- For `64 ≤ m ≤ 200`, searching up to 203 finds a prime divisor of
`m * (m + 1) * (m + 2) * (m + 3)` and a smaller prime that does not divide it. -/
private theorem prime_gap : ∀ m : Fin 201, 63 < m.val →
    let n := m.val * (m.val + 1) * (m.val + 2) * (m.val + 3)
    ∃ p : Fin 204, p.val ∣ n ∧ p.val.Prime ∧ ∃ q : Fin p.val, ¬ q.val ∣ n ∧ q.val.Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a398140_R1.H1 := by
  intro m hm _ hpc
  by_contra h
  obtain ⟨p, hpd, hp, q, hqd, hq⟩ := prime_gap ⟨m, Nat.lt_succ_of_le hm⟩ (Nat.lt_of_not_ge h)
  exact hqd (hpc p.val q.val hp hq q.isLt hpd)
