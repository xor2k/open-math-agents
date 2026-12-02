import OMAReductions.R_oeis_a391563_R1
import Mathlib

private def reverseDecimal (r : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 r).reverse

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Every integer from 12 to 300 admits a representation with a prime `r ≤ 241`. -/
private theorem boundedRepresentations :
    ∀ n : Fin 301, 12 ≤ n.val → ∃ r : Fin 242,
      r.val.Prime ∧ (n.val - reverseDecimal r.val).Prime ∧
        n.val - reverseDecimal r.val + reverseDecimal r.val = n.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  intro n hn h12
  obtain ⟨r, hr, hp, hsum⟩ := boundedRepresentations ⟨n, Nat.lt_succ_of_le hn⟩ h12
  exact ⟨n - reverseDecimal r.val, r.val, hp, hr, hsum⟩
