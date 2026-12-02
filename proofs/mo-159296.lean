import OMAStatements.S_mo_159296

-- Remove a prime square from each positive number that is not square-free.
-- adapted from `decompose` in proofs/oeis-a339744.lean
private theorem decomposePositive (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, by simp, hsf⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, m, hm⟩ := hsf
      have hmpos : 0 < m :=
        Nat.pos_of_ne_zero fun h => hn.ne' (by simpa [h] using hm)
      have hpp : 1 < p * p := by nlinarith [hp.two_le]
      have hlt : m < n := by
        rw [hm]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpp hmpos
      obtain ⟨a, b, hab, ha⟩ := ih m hlt hmpos
      refine ⟨a, p * b, ?_, ha⟩
      rw [hm, ← hab]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, by simp, squarefree_one⟩
  · exact decomposePositive n hn
