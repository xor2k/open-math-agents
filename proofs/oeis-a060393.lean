import OMAStatements.S_oeis_a060393

open OMA.S_oeis_a060393

namespace OMA.S_oeis_a060393

lemma avoidingResidue (q : ℕ) (hq : q.Prime) :
    ∃ a : ZMod q, ∀ x : ZMod q, x ^ 2 + x + a ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let f : ZMod q → ZMod q := fun x => -(x ^ 2 + x)
  have hn : ¬ Function.Injective f := by
    intro hi
    have hz : (0 : ZMod q) = -1 := hi (by dsimp [f]; ring)
    have hne : (0 : ZMod q) ≠ 1 := zero_ne_one
    apply hne
    have h := congrArg Neg.neg hz
    simp at h
  have hs : ¬ Function.Surjective f := fun hs =>
    hn ((Finite.injective_iff_surjective).2 hs)
  rw [Function.Surjective] at hs
  push Not at hs
  obtain ⟨a, ha⟩ := hs
  refine ⟨a, fun x hx => ha x ?_⟩
  dsimp [f]
  linear_combination -hx

lemma primeNotDvdFactorial (q n : ℕ) (hq : q.Prime) (h : n < q) :
    ¬ q ∣ n.factorial := by
  induction n with
  | zero =>
    simp [hq.ne_one]
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (Nat.succ_pos n) hd)
    · exact ih (by omega) hd

lemma realizeResidues (a : (q : ℕ) → ZMod q) (n : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ q ≤ n, Nat.Prime q → (m : ZMod q) = a q := by
  induction n with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro q hq hprime
    have := hprime.two_le
    omega
  | succ n ih =>
    obtain ⟨m, hm2, hm⟩ := ih
    by_cases hp : (n + 1).Prime
    · let : Fact (n + 1).Prime := ⟨hp⟩
      let : NeZero (n + 1) := ⟨hp.ne_zero⟩
      let d : ZMod (n + 1) := n.factorial
      have hd : d ≠ 0 := fun h =>
        primeNotDvdFactorial (n + 1) n hp (Nat.lt_succ_self n)
          ((ZMod.natCast_eq_zero_iff n.factorial (n + 1)).1 h)
      let t : ZMod (n + 1) := (a (n + 1) - (m : ZMod (n + 1))) / d
      refine ⟨m + n.factorial * t.val, by omega, ?_⟩
      intro q hqn hq
      rcases Nat.eq_or_lt_of_le hqn with rfl | hlt
      · push_cast
        rw [ZMod.natCast_zmod_val]
        change (m : ZMod (n + 1)) + d * t = a (n + 1)
        dsimp only [t]
        field_simp [hd]
        ring
      · have hdiv : q ∣ n.factorial := Nat.dvd_factorial hq.pos (by omega)
        have hz : (n.factorial : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff n.factorial q).2 hdiv
        push_cast
        rw [hz, zero_mul, add_zero, hm q (by omega) hq]
    · refine ⟨m, hm2, fun q hq hprime => hm q ?_ hprime⟩
      have hne : q ≠ n + 1 := fun e => hp (e ▸ hprime)
      omega

lemma existsSmallestEulerTrinomialPrime (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := by
  classical
  have hres : ∀ q : ℕ, ∃ a : ZMod q,
      (q = p → a = 0) ∧ (q.Prime → q < p → ∀ x : ZMod q, x ^ 2 + x + a ≠ 0) := by
    intro q
    by_cases h : q.Prime ∧ q < p
    · obtain ⟨a, ha⟩ := avoidingResidue q h.1
      exact ⟨a, fun he => (Nat.ne_of_lt h.2 he).elim, fun _ _ => ha⟩
    · exact ⟨0, fun _ => rfl, fun hq hlt => (h ⟨hq, hlt⟩).elim⟩
  choose a ha using hres
  obtain ⟨m, hm, hc⟩ := realizeResidues a p
  refine ⟨m, hm, hp, 0, ?_, ?_⟩
  · have hcast : (m : ZMod p) = 0 := (hc p le_rfl hp).trans ((ha p).1 rfl)
    simpa using (ZMod.natCast_eq_zero_iff m p).1 hcast
  · intro q hq h
    by_contra! hlt
    obtain ⟨j, hj⟩ := h
    have hz := (ZMod.natCast_eq_zero_iff _ q).2 hj
    push_cast at hz
    rw [hc q hlt.le hq] at hz
    exact (ha q).2 hq hlt (j : ZMod q) hz

end OMA.S_oeis_a060393

theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  classical
  intro n hn p
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  have hmex := existsSmallestEulerTrinomialPrime p hp
  let m := Nat.find hmex
  have hm : 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := Nat.find_spec hmex
  have hmmin : ∀ m' : ℕ, 2 ≤ m' → m' < m → ¬ IsSmallestEulerTrinomialPrime m' p := by
    intro m' hm' hlt h
    exact Nat.find_min hmex hlt ⟨hm', h⟩
  have hkex : ∃ k : ℕ, p ∣ k ^ 2 + k + m := by
    obtain ⟨_, k, hk, _⟩ := hm.2
    exact ⟨k, hk⟩
  let k := Nat.find hkex
  have hk : p ∣ k ^ 2 + k + m := Nat.find_spec hkex
  have hkmin : ∀ j : ℕ, j < k → ¬ p ∣ j ^ 2 + j + m := fun _ h => Nat.find_min hkex h
  refine ⟨k, ⟨m, hm.1, hm.2, hmmin, hk, hkmin⟩, ?_⟩
  rintro k' ⟨m', hm'2, hm'p, hm'min, hk', hk'min⟩
  have he : m' = m := by
    apply Nat.le_antisymm
    · by_contra! h
      exact hm'min m hm.1 h hm.2
    · exact Nat.find_min' hmex ⟨hm'2, hm'p⟩
  subst m'
  apply Nat.le_antisymm
  · by_contra! h
    exact hk'min k h hk
  · exact Nat.find_min' hkex hk'
