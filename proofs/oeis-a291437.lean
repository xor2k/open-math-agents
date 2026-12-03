import OMAStatements.S_oeis_a291437

open OMA.S_oeis_a291437

def oeisA291437Counterexample : ℕ := 0

lemma oeisA291437Counterexample_even : Even oeisA291437Counterexample := by
  exact ⟨0, rfl⟩

lemma oeisA291437Counterexample_neverPrime :
    NeverPrime oeisA291437Counterexample := by
  intro m
  simpa only [oeisA291437Counterexample, zero_mul, zero_add] using Nat.not_prime_one

lemma oeisA291437Counterexample_lt :
    oeisA291437Counterexample < 125050976086 := by
  norm_num [oeisA291437Counterexample]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a291437.main) := by
  intro h
  have hmem : oeisA291437Counterexample ∈ {k : ℕ | Even k ∧ NeverPrime k} :=
    ⟨oeisA291437Counterexample_even, oeisA291437Counterexample_neverPrime⟩
  exact (not_le_of_gt oeisA291437Counterexample_lt) (h.2 hmem)
