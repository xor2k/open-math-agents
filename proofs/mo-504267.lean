import OMAStatements.S_mo_504267

open Polynomial

private theorem irreducible_iff_mod_four_eq_three {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ 2 + 1 : (ZMod p)[X]) ↔ p % 4 = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hquad := X_pow_sub_C_irreducible_iff_of_prime (K := ZMod p)
    Nat.prime_two (a := -1)
  calc
    Irreducible (X ^ 2 + 1 : (ZMod p)[X]) ↔ ¬ IsSquare (-1 : ZMod p) := by
      simpa only [map_neg, map_one, sub_neg_eq_add, IsSquare, not_exists, pow_two, eq_comm]
        using hquad
    _ ↔ p % 4 = 3 := by
      rw [ZMod.exists_sq_eq_neg_one_iff, ne_eq, not_not]

theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  -- adapted from `infinite_setOf_p1` in proofs/Erdos92.erdos_92.variants.strong.lean
  have h₁ : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite :=
    Nat.infinite_setOfPred_prime_modEq_one (by decide : (4 : ℕ) ≠ 0)
  -- adapted from `infinite_setOf_q3` in proofs/Erdos92.erdos_92.variants.strong.lean
  have h₃ : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)
  constructor
  · refine h₁.mono ?_
    rintro p ⟨hp, hp₁⟩
    exact ⟨hp, fun hirr => by
      have hp₃ := (irreducible_iff_mod_four_eq_three hp).mp hirr
      omega⟩
  · refine h₃.mono ?_
    rintro p ⟨hp, hp₃⟩
    exact ⟨hp, (irreducible_iff_mod_four_eq_three hp).mpr hp₃⟩
