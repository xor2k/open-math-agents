import OMAStatements.S_oeis_a389638

open OMA.S_oeis_a389638

private def smallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19]

private def addSquares (ns : List Nat) : List Nat :=
  (smallPrimes.flatMap fun p => ns.map fun n => p ^ 2 + n).eraseDups

private def squareSums : List Nat :=
  addSquares (addSquares (addSquares (addSquares [0])))

private lemma mem_addSquares {ns : List Nat} {n : Nat} :
    n ∈ addSquares ns ↔ ∃ p ∈ smallPrimes, ∃ t ∈ ns, p ^ 2 + t = n := by
  simp [addSquares]

private lemma mem_squareSums {n : Nat} :
    n ∈ squareSums ↔ ∃ p ∈ smallPrimes, ∃ q ∈ smallPrimes,
      ∃ r ∈ smallPrimes, ∃ s ∈ smallPrimes,
        n = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  simp only [squareSums, mem_addSquares, List.mem_singleton, exists_eq_left, Nat.add_zero]
  constructor
  · rintro ⟨p, hp, t, ⟨q, hq, u, ⟨r, hr, v, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p, hp, q, hq, r, hr, s, hs, by simp only [Nat.add_assoc]⟩
  · rintro ⟨p, hp, q, hq, r, hr, s, hs, rfl⟩
    exact ⟨p, hp, _, ⟨q, hq, _, ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩,
      by simp only [Nat.add_assoc]⟩

private lemma prime_mem_small (p : Nat) (hp : p.Prime) (hb : p ^ 2 ≤ 396) :
    p ∈ smallPrimes := by
  have hp19 : p ≤ 19 := by
    by_contra! h
    have hs : 20 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  revert hp
  interval_cases p <;> decide

private lemma prime_of_mem_small {p : Nat} (hp : p ∈ smallPrimes) : p.Prime := by
  have hall : ∀ q ∈ smallPrimes, Nat.Prime q := by decide
  exact hall p hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma checked_table :
    (List.range 199).filter (fun k => decide (2 * k ∈ squareSums)) =
      (List.range 199).filter (fun k => decide (k ∈ terms)) := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a389638.main := by
  intro k hk
  have hmem : k ∈ List.range 199 := List.mem_range.mpr (by
    have hb := Finset.mem_Icc.mp hk
    omega)
  have htable := congrArg (fun l : List Nat => k ∈ l) checked_table
  have hmatch : (2 * k ∈ squareSums) ↔ k ∈ terms := by
    apply Iff.of_eq
    simpa only [List.mem_filter, decide_eq_true_eq, hmem, true_and] using htable
  rw [← hmatch, mem_squareSums]
  have hb := Finset.mem_Icc.mp hk
  constructor
  · rintro ⟨p, q, r, s, hp, hq, hr, hs, heq⟩
    exact ⟨p, prime_mem_small p hp (by omega), q, prime_mem_small q hq (by omega),
      r, prime_mem_small r hr (by omega), s, prime_mem_small s hs (by omega), heq⟩
  · rintro ⟨p, hp, q, hq, r, hr, s, hs, heq⟩
    exact ⟨p, q, r, s, prime_of_mem_small hp, prime_of_mem_small hq,
      prime_of_mem_small hr, prime_of_mem_small hs, heq⟩
