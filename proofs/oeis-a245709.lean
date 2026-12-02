import OMAStatements.S_oeis_a245709

open OMA.S_oeis_a245709

private theorem next_odd {p : ℕ} (hp : p.Prime) : Odd (next p) := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
  have h : p < next p ∧ (next p).Prime :=
    Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime}) ⟨q, by omega, hprime⟩
  exact h.2.odd_of_ne_two (by have := hp.two_le; omega)

private theorem shift_odd (n : ℕ) : Odd (shift n) := by
  unfold shift
  have odd_prod (l : List ℕ) (h : ∀ p ∈ l, p.Prime) : Odd (l.map next).prod := by
    induction l with
    | nil => exact odd_one
    | cons p l ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (next_odd (h p (List.mem_cons_self))).mul
          (ih fun q hq => h q (List.mem_cons_of_mem p hq))
  exact odd_prod _ fun _ hp => Nat.prime_of_mem_primeFactorsList hp

private theorem perm_mod_two (n : ℕ) : perm n % 2 = n % 2 := by
  rw [perm.eq_def]
  split_ifs with hsmall heven
  · rfl
  · have hshift := Nat.odd_iff.mp (shift_odd (perm (n / 2)))
    omega
  · have hshift := Nat.odd_iff.mp (shift_odd (1 + perm (n / 2)))
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := by
  intro n hn
  obtain ⟨e, _, he, hdiv⟩ := hn.2.1
  have hpar := perm_mod_two e
  have heq : e = 2 * n := by omega
  subst e
  unfold evenHalf
  omega
