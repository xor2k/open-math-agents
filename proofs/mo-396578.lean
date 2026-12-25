import OMAStatements.S_mo_396578

/-!
Source: https://mathoverflow.net/questions/396578
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Genus of X_0(p) for primes p at least 5, by residue mod 12:
g = (p-13)/12, (p-5)/12, (p-7)/12, (p+1)/12 for p = 1, 5, 7, 11 mod 12.
We prove g = 0 exactly for p in 5, 7, 13 among such p, and g grows at least
like (p-13)/12, so dim J_0(p) and hence the minus part is unbounded.
Scope: the dimension formula consequence, not the rank or simplicity questions.
-/

open OMA.S_mo_396578

theorem OMA.solution : type_of% @OMA.S_mo_396578.main := by
  intro p hp h5
  have h2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  unfold genusX0
  constructor
  · constructor
    · intro h
      split_ifs at h <;> omega
    · rintro (rfl | rfl | rfl) <;> decide
  · split_ifs <;> omega
