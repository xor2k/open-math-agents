import OMAStatements.S_mo_116244
open OMA.S_mo_116244

theorem OMA.solution : type_of% @OMA.S_mo_116244.main := by
  intro k hk
  refine ⟨(-1 : ℚ) ^ (k + 1) * 2 ^ (2 * k - 1) * bernoulli (2 * k) /
    ((2 * k).factorial : ℚ), ?_⟩
  have h := hasSum_zeta_nat (k := k) (Nat.ne_of_gt hk)
  convert h using 1
  push_cast
  ring
