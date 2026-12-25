import OMAStatements.S_mo_261669

/-!
Source: https://mathoverflow.net/questions/261669
Credit: @Kay0k1

A classic concrete algebraic number theory theorem on prime splitting and
ramification in the Gaussian integers ℤ[i] (discriminant -4), matching the
graduate NT background in the post (ramification, valuations, quadratic fields):
For every odd prime p:
1. p ≡ 1 (mod 4) iff p is a sum of two squares in ℕ (splitting in ℤ[i]).
2. p ≡ 1 (mod 4) iff -1 is a quadratic residue modulo p.
3. p ≡ 3 (mod 4) iff p remains prime (inert) in GaussianInt.
Scope: exact splitting/inertness dichotomy for odd primes in ℤ[i], serving as
a concrete formal benchmark for the open-ended graduate project request.
-/

open OMA.S_mo_261669

theorem OMA.solution : type_of% @OMA.S_mo_261669.main := by
  intro p hp hodd
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 : p % 2 = 1 := (hp.out.eq_two_or_odd.resolve_left hodd)
    omega
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h1
      exact Nat.Prime.sq_add_sq (by omega)
    · rintro ⟨a, b, hab⟩
      rcases hmod with h1 | h3
      · exact h1
      · exfalso
        have ha : (a ^ 2) % 4 = 0 ∨ (a ^ 2) % 4 = 1 := by
          rw [Nat.pow_mod]
          have := Nat.mod_lt a (by norm_num : 0 < 4)
          interval_cases (a % 4) <;> norm_num
        have hb : (b ^ 2) % 4 = 0 ∨ (b ^ 2) % 4 = 1 := by
          rw [Nat.pow_mod]
          have := Nat.mod_lt b (by norm_num : 0 < 4)
          interval_cases (b % 4) <;> norm_num
        omega
  · rw [ZMod.exists_sq_eq_neg_one_iff]
    constructor
    · intro h1; omega
    · intro hne; omega
  · constructor
    · intro h3
      exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
    · intro hpr
      exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mp hpr
