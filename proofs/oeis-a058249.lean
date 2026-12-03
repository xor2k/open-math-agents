import OMAStatements.S_oeis_a058249

open OMA.S_oeis_a058249

theorem OMA.solution : type_of% @OMA.S_oeis_a058249.main := by
  classical
  intro n hn
  let x : Nat := 2 ^ n
  have hx : 2 ≤ x := by
    obtain ⟨m, hm⟩ : ∃ m : Nat, n = m + 1 := ⟨n - 1, by omega⟩
    change 2 ≤ (2 : Nat) ^ n
    rw [hm, pow_succ]
    have hpow : 0 < (2 : Nat) ^ m := by positivity
    omega
  have upperExists : ∃ p : Nat, x ≤ p ∧ Nat.Prime p :=
    Nat.exists_infinite_primes x
  let p : Nat := Nat.find upperExists
  have hp : x ≤ p ∧ Nat.Prime p := Nat.find_spec upperExists
  have hp_min : ∀ r : Nat, Nat.Prime r → x ≤ r → p ≤ r := by
    intro r hr hxr
    exact Nat.find_min' upperExists ⟨hxr, hr⟩
  have lowerExists : ∃ k : Nat, Nat.Prime (x - k) := by
    refine ⟨x - 2, ?_⟩
    have hsub : x - (x - 2) = 2 := by omega
    rw [hsub]
    exact Nat.prime_two
  let k : Nat := Nat.find lowerExists
  let q : Nat := x - k
  have hq : Nat.Prime q := Nat.find_spec lowerExists
  have hqx : q ≤ x := Nat.sub_le x k
  have hq_max : ∀ r : Nat, Nat.Prime r → r ≤ x → r ≤ q := by
    intro r hr hrx
    have hsub : x - (x - r) = r := by omega
    have hwitness : Nat.Prime (x - (x - r)) := by
      rw [hsub]
      exact hr
    have hk : k ≤ x - r := Nat.find_min' lowerExists hwitness
    change r ≤ x - k
    omega
  refine ⟨p - q, ?_, ?_⟩
  · unfold IsPrimeGapAt
    exact ⟨p, q, hp.2, hq, rfl, hqx, hp.1, hp_min, hq_max⟩
  · intro e he
    unfold IsPrimeGapAt at he
    rcases he with ⟨p', q', hp', hq', heq, hq'x, hxp', hp'_min, hq'_max⟩
    have hp_eq : p' = p :=
      le_antisymm (hp'_min p hp.2 hp.1) (hp_min p' hp' hxp')
    have hq_eq : q' = q :=
      le_antisymm (hq_max q' hq' hq'x) (hq'_max q hq hqx)
    rw [heq, hp_eq, hq_eq]
