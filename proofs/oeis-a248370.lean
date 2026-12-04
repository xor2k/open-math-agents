import OMAStatements.S_oeis_a248370

open OMA.S_oeis_a248370

theorem OMA.solution : type_of% @OMA.S_oeis_a248370.main := by
  intro a ha n
  rcases ha with ⟨h0, h1, hstep⟩
  have hterms (k : ℕ) : 3 ≤ a (k + 1) ∧ (a (k + 1)).Prime := by
    induction k with
    | zero => norm_num [h1]
    | succ k ih =>
        have hp : (a (k + 1 + 1)).Prime ∧
            a (k + 1) < a (k + 1 + 1) ∧
            (a (k + 1 + 1) % a (k + 1)).Prime :=
          (hstep (k + 1) (by omega)).1
        exact ⟨by have := ih.1; have := hp.2.1; omega, hp.1⟩
  cases n with
  | zero => norm_num [h0, h1]
  | succ k =>
      let x := a (k + 1)
      let p := a (k + 1 + 1)
      change ((x + 2).Prime → p = x + 2) ∧ (¬ (x + 2).Prime → p > 2 * x)
      have hleast : IsLeast {q : ℕ | q.Prime ∧ x < q ∧ (q % x).Prime} p :=
        hstep (k + 1) (by omega)
      have hx : 3 ≤ x := (hterms k).1
      have hxprime : x.Prime := (hterms k).2
      have ⟨hpprime, hxp, hres⟩ : p.Prime ∧ x < p ∧ (p % x).Prime := hleast.1
      obtain ⟨i, hi⟩ := hxprime.odd_of_ne_two (by omega)
      obtain ⟨j, hj⟩ := hpprime.odd_of_ne_two (by omega)
      have hmod (r : ℕ) (hr : r < x) : (x + r) % x = r := by
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      constructor
      · intro ht
        have hmem : x + 2 ∈ {q : ℕ | q.Prime ∧ x < q ∧ (q % x).Prime} := by
          refine ⟨ht, by omega, ?_⟩
          rw [hmod 2 (by omega)]
          exact Nat.prime_two
        have hle : p ≤ x + 2 := hleast.2 hmem
        omega
      · intro ht
        by_contra hn
        let r := p - x
        have heq : p = x + r := by dsimp [r]; omega
        have hr : r < x := by omega
        have hrprime : r.Prime := by
          rwa [heq, hmod r hr] at hres
        have hr2 : r = 2 := by
          by_contra hne
          obtain ⟨s, hs⟩ := hrprime.odd_of_ne_two hne
          omega
        apply ht
        convert hpprime using 1
        omega
