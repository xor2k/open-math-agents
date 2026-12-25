import OMAStatements.S_mo_297612

open OMA.S_mo_297612

theorem OMA.solution : type_of% @OMA.S_mo_297612.main := by
  intro S hprime l _
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    funext q
    have hq : Nat.Prime q.1 := hprime q.1 q.2
    have : Fact (Nat.Prime q.1) := ⟨hq⟩
    have hne : ∀ p : S, ((p.1 : ℚ) ^ (e p)) ≠ 0 := by
      intro p
      exact zpow_ne_zero (e p) (Nat.cast_ne_zero.mpr (hprime p.1 p.2).ne_zero)
    have hval_prod : ∀ (t : Finset S),
        padicValRat q.1 (∏ p ∈ t, ((p.1 : ℚ) ^ (e p))) =
        ∑ p ∈ t, padicValRat q.1 ((p.1 : ℚ) ^ (e p)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp [padicValRat.one]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hsne : (∏ p ∈ s, ((p.1 : ℚ) ^ (e p))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun p _ => hne p)
        rw [padicValRat.mul (hne a) hsne, ih]
    have hval : padicValRat q.1 (∏ p : S, ((p.1 : ℚ) ^ (e p))) = 0 := by
      rw [he, padicValRat.one]
    rw [hval_prod Finset.univ] at hval
    have hsum : ∑ p : S, padicValRat q.1 ((p.1 : ℚ) ^ (e p)) = e q := by
      rw [Finset.sum_eq_single q]
      · rw [padicValRat.zpow]
        have hself : padicValRat q.1 (q.1 : ℚ) = 1 := by
          rw [padicValRat.of_nat]
          exact_mod_cast padicValNat.self hq.one_lt
        rw [hself, mul_one]
      · intro p _ hpq
        rw [padicValRat.zpow]
        have hp : Nat.Prime p.1 := hprime p.1 p.2
        have hne_val : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        have hndvd : ¬ q.1 ∣ p.1 := by
          intro hdvd
          exact hne_val ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
        have hzero : padicValRat q.1 (p.1 : ℚ) = 0 := by
          rw [padicValRat.of_nat]
          exact_mod_cast padicValNat.eq_zero_of_not_dvd hndvd
        rw [hzero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ q) h
    rw [hsum] at hval
    exact hval
  · intro u v huv
    funext p
    have h := congrFun huv p
    exact (algebraMap ℚ ℚ_[l]).injective h
  · simpa [LinearMap.baseChange_id] using Function.injective_id
