import OMAStatements.S_mo_205953

open OMA.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  have hf : StrictMono (fun n : ℕ => 2 * n ^ 3 + 1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change 2 * n ^ 3 + 1 < 2 * (n + 1) ^ 3 + 1
    have hs : 2 * (n + 1) ^ 3 + 1 =
        (2 * n ^ 3 + 1) + (6 * n ^ 2 + 6 * n) + 2 := by
      ring
    rw [hs]
    omega
  intro t
  constructor
  · unfold values
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  · intro n
    constructor
    · intro h
      by_cases hnt : n ≤ t
      · exact hnt
      · exact False.elim ((not_lt_of_ge h) (hf (lt_of_not_ge hnt)))
    · intro h
      exact hf.monotone h
