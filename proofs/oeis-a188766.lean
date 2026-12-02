import OMAStatements.S_oeis_a188766

open OMA.S_oeis_a188766

theorem OMA.solution : type_of% @OMA.S_oeis_a188766.main := by
  intro n
  unfold InSeq IsComposite
  constructor
  · rintro ⟨hn, hOne | ⟨hGt, hNotPrime⟩⟩
    · exact ⟨hn, hOne.symm ▸ Nat.one_ne_zero, hOne.symm ▸ Nat.not_prime_one⟩
    · exact ⟨hn, Nat.ne_of_gt (lt_trans Nat.zero_lt_one hGt), hNotPrime⟩
  · rintro ⟨hn, hNonzero, hNotPrime⟩
    by_cases hOne : goldbachCount n = 1
    · exact ⟨hn, Or.inl hOne⟩
    · exact ⟨hn, Or.inr ⟨by omega, hNotPrime⟩⟩
