import OMAStatements.S_oeis_a273379

namespace OMA.OeisA273379

/-- Lower bounds on successive primes, starting at 2. -/
private def nextBound (p : ℕ) : ℕ :=
  if p = 3 then 5 else if p = 5 then 7 else if p = 7 then 11 else
  if p = 11 then 13 else if p = 13 then 17 else if p = 17 then 19 else
  if p = 19 then 23 else p + 1

private theorem le_nextBound (p : ℕ) : p ≤ nextBound p := by
  unfold nextBound
  split_ifs <;> omega

private theorem nextBound_le {p q : ℕ} (h : p < q) (hq : q.Prime) :
    nextBound p ≤ q := by
  unfold nextBound
  split_ifs <;> (try subst p) <;> (try omega) <;> by_contra! h' <;>
    interval_cases q <;> norm_num at hq

/-- Try successive positive exponents, dividing the remaining budget by `p` at each step. -/
private def checkPowers (next : ℕ → ℕ → Bool) (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, budget, exponent, count =>
    if budget = 0 then true else
      next budget (count * (exponent + 1)) &&
      checkPowers next p fuel (budget / p) (exponent + 1) count

/-- Check the divisor count for every possible continuation of the ordered prime factorization.
The state tracks the remaining product budget and the divisor-count multiplier. Each step
checks the option of ending the factorization and all feasible positive exponents at the current
prime lower bound. At zero fuel a positive remaining budget is rejected. -/
private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, budget, _ => budget == 0
  | fuel + 1, lower, budget, count =>
    if budget = 0 then true else
      decide (count ≤ 768) &&
      checkPowers (check fuel (nextBound lower)) lower 26 (budget / lower) 1 count

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : check 9 2 107442719 1 = true := by rfl

private theorem checkPowers_sound (next : ℕ → ℕ → Bool) (p fuel budget exponent count k : ℕ)
    (h : checkPowers next p fuel budget exponent count = true) (hk : k < fuel)
    (hb : 0 < budget / p ^ k) :
    next (budget / p ^ k) (count * (exponent + k + 1)) = true := by
  induction k generalizing fuel budget exponent with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [pow_zero, Nat.div_one, Nat.add_zero] at hb ⊢
      rw [checkPowers, if_neg (by omega), Bool.and_eq_true] at h
      exact h.1
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hdiv : budget / p / p ^ k = budget / p ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hnonzero : budget ≠ 0 := by
        intro hzero
        simp [hzero] at hb
      rw [checkPowers, if_neg hnonzero, Bool.and_eq_true] at h
      have hnext := ih fuel (budget / p) (exponent + 1) h.2 (by omega) (by rwa [hdiv])
      simpa only [hdiv, show exponent + 1 + k + 1 = exponent + (k + 1) + 1 by omega] using hnext

private theorem primePowerProduct_pos (e : ℕ → ℕ) {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) : 0 < (ps.map (fun p => p ^ e p)).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact Nat.pow_pos (hps p hp).pos

private theorem check_sound (e : ℕ → ℕ) (fuel lower budget count : ℕ) (ps : List ℕ)
    (hlower : 2 ≤ lower) (hbudget : budget ≤ 107442719)
    (hps : ∀ p ∈ ps, p.Prime ∧ lower ≤ p ∧ 0 < e p)
    (hsorted : ps.Pairwise (· < ·)) (hprod : (ps.map (fun p => p ^ e p)).prod ≤ budget)
    (hcheck : check fuel lower budget count = true) :
    count * (ps.map (fun p => e p + 1)).prod ≤ 768 := by
  induction fuel generalizing lower budget count ps <;>
    have hb : 0 < budget := (primePowerProduct_pos e (fun p hp => (hps p hp).1)).trans_le hprod
  case zero => simp [check, hb.ne'] at hcheck
  case succ fuel ih =>
    rw [check, if_neg hb.ne', Bool.and_eq_true, decide_eq_true_eq] at hcheck
    cases ps with
    | nil => simpa using hcheck.1
    | cons p ps =>
      obtain ⟨_, hpLower, hpExp⟩ := hps p List.mem_cons_self
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpExp.ne'
      have htail : ∀ q ∈ ps, q.Prime ∧ nextBound lower ≤ q ∧ 0 < e q := by
        intro q hq
        obtain ⟨hqPrime, _, hqExp⟩ := hps q (List.mem_cons_of_mem _ hq)
        have hpq := (List.pairwise_cons.mp hsorted).1 q hq
        exact ⟨hqPrime, nextBound_le (hpLower.trans_lt hpq) hqPrime, hqExp⟩
      have htailPos := primePowerProduct_pos e (fun q hq => (htail q hq).1)
      have hmul : lower ^ (k + 1) * (ps.map (fun q => q ^ e q)).prod ≤ budget := by
        simp only [List.map_cons, List.prod_cons, hk] at hprod
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpLower _)).trans hprod
      -- Any exponent of 27 or more already exceeds the original budget at base 2.
      have hkBound : k < 26 := by
        by_contra! hkBound
        have hpow : 2 ^ 27 ≤ lower ^ (k + 1) :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
            (Nat.pow_le_pow_left hlower _)
        have hlarge := hpow.trans ((Nat.le_mul_of_pos_right _ htailPos).trans hmul)
        norm_num at hlarge
        omega
      have hrest : (ps.map (fun q => q ^ e q)).prod ≤ budget / lower / lower ^ k := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by simpa [Nat.mul_comm] using hmul)
      have hnext := checkPowers_sound _ _ _ _ _ _ _ hcheck.2 hkBound (htailPos.trans_le hrest)
      have hresult := ih (nextBound lower) (budget / lower / lower ^ k) (count * (1 + k + 1)) ps
        (hlower.trans (le_nextBound lower))
        ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hbudget))
        htail (List.pairwise_cons.mp hsorted).2 hrest hnext
      simpa only [List.map_cons, List.prod_cons, hk, Nat.succ_eq_add_one, Nat.add_comm 1 k,
        Nat.mul_assoc] using hresult

private theorem divisor_bound (m : ℕ) (hm : 0 < m) (hm' : m < 107442720) :
    m.divisors.card ≤ 768 := by
  let ps := m.primeFactors.sort
  have hprod (f : ℕ → ℕ) : (ps.map f).prod = m.primeFactors.prod f := by
    rw [← List.prod_toFinset f (m.primeFactors.sort_nodup _), Finset.sort_toFinset]
  rw [Nat.card_divisors hm.ne', ← hprod]
  have h := check_sound m.factorization 9 2 107442719 1 ps (by decide) le_rfl
    (fun p hp => by
      have ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_sort _ |>.mp hp)
      exact ⟨hpPrime, hpPrime.two_le, hpPrime.factorization_pos_of_dvd hm.ne' hpDvd⟩)
    m.primeFactors.sortedLT_sort.pairwise
    (by rw [hprod, ← Nat.prod_primeFactors_pow_factorization hm.ne']; omega) certificate
  simpa only [one_mul] using h

private theorem witness_factors : (107442720 : ℕ).primeFactorsList =
    [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 19] := by
  have h := Nat.primeFactorsList_unique (n := 107442720)
    (l := [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 17, 19]) (by decide)
    (by norm_num [List.forall_mem_cons])
  exact (h.eq_of_pairwise' (by decide) (Nat.primeFactorsList_sorted _).pairwise).symm

private theorem witness_card : (107442720 : ℕ).divisors.card = 768 := by
  rw [Nat.card_divisors (by decide : 107442720 ≠ 0)]
  simp_rw [← Nat.primeFactorsList_count_eq]
  rw [← Nat.toFinset_factors, witness_factors]
  decide

end OMA.OeisA273379

open OMA.S_oeis_a273379 OMA.OeisA273379 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273379.main := by
  refine ⟨107442720, 13, 17, 19, ⟨by decide, ?_⟩, ?_, ?_, by decide, by decide, by decide, ?_⟩
  · intro m hm hm'
    rw [witness_card]
    exact divisor_bound m hm hm'
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro t ht hlo hhi
    interval_cases t <;> norm_num at ht
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro t ht hlo hhi
    interval_cases t
    norm_num at ht
  · intro t ht hdvd
    have hmem := (Nat.mem_primeFactorsList (by decide : 107442720 ≠ 0)).2 ⟨ht, hdvd⟩
    rw [witness_factors] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
