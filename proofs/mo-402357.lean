import OMAStatements.S_mo_402357

open scoped BigOperators

/-- If complementary divisors have distinct residues that sum to zero, the divisor sum
vanishes modulo the modulus. For a perfect number this forces twice its residue to vanish. -/
private theorem not_perfect_of_pair_residues {n m : ℕ} {r : ZMod m}
    (hn : (n : ZMod m) = r) (hr : 2 * r ≠ 0)
    (hpair : ∀ a b : ZMod m, a * b = r → a + b = 0 ∧ a ≠ b) :
    ¬ Nat.Perfect n := by
  intro hp
  have pair (d : ℕ) (hd : d ∈ n.divisors) :
      (d : ZMod m) + (↑(n / d) : ZMod m) = 0 ∧
        (d : ZMod m) ≠ (↑(n / d) : ZMod m) :=
    hpair _ _ (by rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hn])
  have hsum : ∑ d ∈ n.divisors, (d : ZMod m) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d)
      (fun d hd => (pair d hd).1) ?_ ?_ ?_
    · intro d hd _ h
      exact (pair d hd).2 (congrArg (fun x : ℕ => (x : ZMod m)) h.symm)
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hp.2.ne'⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hp.2.ne'
  rw [← Nat.cast_sum, (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp,
    Nat.cast_mul, Nat.cast_ofNat, hn] at hsum
  exact hr hsum

theorem OMA.solution : type_of% @OMA.S_mo_402357.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp hperfect
    exact (ne_of_lt (hp.deficient_pow (m := k))) hperfect.1
  · intro n hp hn
    have hc : (n : ZMod 4) = 3 := (ZMod.natCast_eq_natCast_iff n 3 4).mpr hn
    exact not_perfect_of_pair_residues hc (by decide) (by decide) hp
  · intro n hp hn
    have hc : (n : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff n 2 3).mpr hn
    exact not_perfect_of_pair_residues hc (by decide) (by decide) hp
