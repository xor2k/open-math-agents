import OMAStatements.S_mo_424839
open OMA.S_mo_424839

lemma OMA.S_mo_424839.frobenius_invariant_iff_trivial
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectRing K p]
    (v : Valuation K Γ) :
    (∀ x, v (frobeniusEquiv K p x) = v x) ↔ ∀ x ≠ 0, v x = 1 := by
  constructor
  · intro h x hx
    have hpow : v x ^ p = v x := by
      simpa [frobenius_def, map_pow] using h x
    have hv : v x ≠ 0 := by
      simpa using hx
    have hpone : 1 < p := hp.out.one_lt
    obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≠ 0 ∧ p = n + 1 :=
      ⟨p - 1, by omega, by omega⟩
    have hc : v x ^ n = 1 := by
      apply mul_right_cancel₀ hv
      simpa [pow_succ] using hpow
    exact (pow_eq_one_iff_left hn).mp hc
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    · have hne : frobeniusEquiv K p x ≠ 0 := by
        simpa using hx
      rw [h _ hne, h x hx]

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  constructor
  · intro K Γ _ _ p _ _ _ v
    exact frobenius_invariant_iff_trivial p v
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨Γ, hΓ, v, ⟨x, hx, hv⟩, hσ⟩ :=
      h (ZMod 2) (frobeniusEquiv (ZMod 2) 2)
    exact hv ((frobenius_invariant_iff_trivial 2 v).mp hσ x hx)
