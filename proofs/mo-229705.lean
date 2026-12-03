import OMAStatements.S_mo_229705

open OMA.S_mo_229705

theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  have hex (a : ℕ) : ∃ q : ℕ, 2 * a ≤ q ∧ q.Prime := by
    obtain ⟨q, hqle, hqprime⟩ := Nat.exists_infinite_primes (2 * a)
    exact ⟨q, by omega, by assumption⟩
  let next (a : ℕ) : ℕ := Classical.choose (hex a)
  have hnext (a : ℕ) : 2 * a ≤ next a ∧ (next a).Prime :=
    Classical.choose_spec (hex a)
  let p (n : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 2 (fun _ a => next a) n
  have hprime (n : ℕ) : (p n).Prime := by
    cases n with
    | zero =>
        change Nat.Prime 2
        exact Nat.prime_two
    | succ n =>
        change (next (p n)).Prime
        exact (hnext (p n)).2
  have hdouble (n : ℕ) : 2 * p n ≤ p (n + 1) := by
    change 2 * p n ≤ next (p n)
    exact (hnext (p n)).1
  have hmono : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hpos : 0 < p n := (hprime n).pos
    calc
      p n < 2 * p n := by omega
      _ ≤ p (n + 1) := hdouble n
  refine ⟨p, hmono, hprime, ?_⟩
  intro m n hmem
  change (1 / 2 : ℝ) < (p n : ℝ) / (p m : ℝ) ∧
    (p n : ℝ) / (p m : ℝ) < 1 at hmem
  have hmpos : (0 : ℝ) < (p m : ℝ) := by
    exact_mod_cast (hprime m).pos
  by_cases hmn : m ≤ n
  · have hle : (p m : ℝ) ≤ (p n : ℝ) := by
      exact_mod_cast (hmono.monotone hmn)
    have hlt : (p n : ℝ) < (p m : ℝ) := by
      simpa only [one_mul] using (div_lt_iff₀ hmpos).mp hmem.2
    exact (not_lt_of_ge hle) hlt
  · have hnm : n + 1 ≤ m := by omega
    have hleNat : 2 * p n ≤ p m :=
      (hdouble n).trans (hmono.monotone hnm)
    have hle : (2 : ℝ) * (p n : ℝ) ≤ (p m : ℝ) := by
      exact_mod_cast hleNat
    have hlt := (lt_div_iff₀ hmpos).mp hmem.1
    linarith only [hle, hlt]
