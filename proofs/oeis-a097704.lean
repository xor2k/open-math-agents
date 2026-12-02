import OMAStatements.S_oeis_a097704

namespace OMA.A097704Proof

open Finset
open scoped BigOperators

-- The valuation estimates, binomial expansion and residue permutation are
-- adapted from oeis-a130654.R1.H1.
section BernoulliDivisibility

/-- `V p k x`: the `p`-adic norm of `x` is at most `p ^ (-k)`. -/
private def V (p : ℕ) (k : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-k)

variable {p : ℕ} [hp : Fact p.Prime]

private theorem p_pos : (0 : ℚ) < p := by exact_mod_cast hp.out.pos

private theorem p_one_lt : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt

private theorem V.zero (k : ℤ) : V p k 0 := by
  unfold V
  rw [padicNorm.zero]
  exact (zpow_pos p_pos _).le

private theorem V.sub {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

private theorem V.mono {j k : ℤ} {x : ℚ} (h : j ≤ k) (hx : V p k x) : V p j x :=
  hx.trans (zpow_le_zpow_right₀ p_one_lt.le (by omega))

private theorem V.mul {j k : ℤ} {x y : ℚ} (hx : V p j x) (hy : V p k y) : V p (j + k) (x * y) := by
  unfold V at *
  rw [padicNorm.mul, neg_add, zpow_add₀ p_pos.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_pos p_pos _).le

private theorem V.mul_int {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p 0 y) : V p k (x * y) := by
  simpa using hx.mul hy

private theorem V.sum {ι : Type*} (s : Finset ι) {k : ℤ} {f : ι → ℚ} (h : ∀ i ∈ s, V p k (f i)) :
    V p k (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_pos p_pos _).le

private theorem V.int (z : ℤ) : V p 0 z := by
  unfold V
  simpa using padicNorm.of_int z

private theorem V.dvd {k : ℕ} {z : ℤ} (h : (p : ℤ) ^ k ∣ z) : V p k z :=
  (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := z)).mp (by exact_mod_cast h)

private theorem V.div_nat {k : ℤ} {x : ℚ} {n : ℕ} (hn : n ≠ 0) (hx : V p k x) :
    V p (k - padicValNat p n) (x / n) := by
  unfold V at *
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [padicNorm.div, padicNorm.eq_zpow_of_nonzero hn', padicValRat.of_nat,
    div_le_iff₀ (zpow_pos p_pos _), ← zpow_add₀ p_pos.ne']
  have e : -(k - (padicValNat p n : ℤ)) + -(padicValNat p n : ℤ) = -k := by ring
  rw [e]
  exact hx

private theorem V.div_unit {k : ℤ} {x : ℚ} {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (hx : V p k x) : V p k (x / c) := by
  unfold V at *
  rwa [padicNorm.div, (padicNorm.int_eq_one_iff c).mpr hc, div_one]

/-- Each `1 / q`, `q` prime, has `p`-adic norm at most `p`. -/
private theorem V_one_div_prime {q : ℕ} (hq : q.Prime) : V p (-1) (1 / q) := by
  unfold V
  rw [neg_neg, zpow_one, padicNorm.div, padicNorm.one]
  by_cases h : q = p
  · rw [h, padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  · have h1 : padicNorm p q = 1 := by
      rw [padicNorm.nat_eq_one_iff]
      intro hd
      exact h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd).symm
    rw [h1, div_one]
    exact p_one_lt.le

/-- von Staudt-Clausen: `p * B_i` is `p`-integral (for odd `p`). -/
private theorem V_bernoulli (hp3 : 3 ≤ p) (i : ℕ) : V p (-1) (bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ho
  · obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
    have e : bernoulli (k + k) = I - ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k,
        (1 : ℚ) / q := by
      rw [← two_mul, hI]
      ring
    rw [e]
    refine V.sub ((V.int I).mono (by norm_num)) (V.sum _ fun q hq => ?_)
    exact V_one_div_prime (Finset.mem_filter.mp hq).2.1
  · rcases Nat.lt_or_ge i 2 with h | h
    · have h1 : i = 1 := by
        obtain ⟨j, rfl⟩ := ho
        omega
      rw [h1, bernoulli_one]
      have e : (-1 / 2 : ℚ) = ((-1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) := by norm_num
      rw [e]
      refine (V.div_unit ?_ (V.int _)).mono (by norm_num)
      intro h2
      have := Int.le_of_dvd (by norm_num) h2
      omega
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]
      exact V.zero _

omit hp in
private theorem binom_two (r N q : ℤ) (n : ℕ) :
    ∃ E : ℤ, (r + N * q) ^ (n + 1) = r ^ (n + 1) + ((n : ℤ) + 1) * N * q * r ^ n + N ^ 2 * E := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E * r + ((n : ℤ) + 1) * q ^ 2 * r ^ n + N * q * E, ?_⟩
    rw [pow_succ, hE]
    push_cast
    ring

omit hp in
/-- Multiplication by a unit permutes the residues modulo `N`. -/
private theorem perm_sum {N c : ℕ} (hN : 0 < N) (hc : Nat.Coprime c N) (f : ℕ → ℤ) :
    ∑ m ∈ range N, f (c * m % N) = ∑ m ∈ range N, f m := by
  have hinj : Set.InjOn (fun m => c * m % N) (range N) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    have h1 : c * x ≡ c * y [MOD N] := hxy
    exact (Nat.ModEq.cancel_left_of_coprime hc.symm h1).eq_of_lt_of_lt hx hy
  have himg : (range N).image (fun m => c * m % N) = range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨a, -, rfl⟩ := hx
      exact Nat.mod_lt _ hN
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image (f := f) hinj, himg]

/-- A primitive root modulo `p`: some `c` with `p ∤ c` and `c^a ≢ 1 (mod p)` when `p - 1 ∤ a`. -/
private theorem exists_c {a : ℕ} (ha : ¬ (p - 1) ∣ a) : ∃ c : ℕ, ¬ p ∣ c ∧ ¬ (p : ℤ) ∣ (c : ℤ) ^ a - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  refine ⟨(g : ZMod p).val, fun h => ?_, fun h => ?_⟩
  · have h0 : (((g : ZMod p).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  · have h0 : ((((g : ZMod p).val : ℤ) ^ a - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    rw [ZMod.natCast_zmod_val, sub_eq_zero] at h0
    have h1 : g ^ a = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h0)
    exact ha (hord ▸ orderOf_dvd_of_pow_eq_one h1)

private theorem V.sum_pow_sub {n : ℕ} (hp5 : 5 ≤ p) (hn : 4 ≤ n) (he : Even n)
    (hpn : p ∣ n) :
    V p 4 ((∑ i ∈ range (p ^ 2), (i : ℚ) ^ n) -
      ((p ^ 2 : ℕ) : ℚ) * bernoulli n) := by
  rw [sum_range_pow, sum_range_succ]
  have hlast : bernoulli n * ((n + 1).choose n) * ((p ^ 2 : ℕ) : ℚ) ^ (n + 1 - n) / (n + 1)
      = ((p ^ 2 : ℕ) : ℚ) * bernoulli n := by
    rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
    push_cast
    field_simp
  rw [hlast, add_sub_cancel_right]
  apply V.sum
  intro i hi
  rw [mem_range] at hi
  by_cases h : i = n - 1
  · have ho : Odd i := by
      obtain ⟨t, ht⟩ := he
      exact ⟨t - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd ho (by omega)]
    simpa using V.zero (p := p) 4
  · have hj : 3 ≤ n + 1 - i := by omega
    have hc : ¬ (p : ℤ) ∣ ((n : ℤ) + 1) := by
      intro hd
      have hh := dvd_sub hd (Int.natCast_dvd_natCast.mpr hpn)
      rw [add_sub_cancel_left] at hh
      exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp hh)
    have hpow : V p (2 * (n + 1 - i) : ℕ) (((p ^ 2 : ℕ) : ℚ) ^ (n + 1 - i)) := by
      have h := V.dvd (p := p) (k := 2 * (n + 1 - i)) (z := (p : ℤ) ^ (2 * (n + 1 - i))) dvd_rfl
      simpa only [pow_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using h
    have hh := ((V_bernoulli (p := p) (by omega) i).mul_int
      (by exact_mod_cast V.int (p := p) ((n + 1).choose i : ℕ))).mul hpow
    have hh' := V.div_unit hc hh
    push_cast at hh'
    apply V.mono _ hh'
    omega

/-- A square prime factor of the index divides the numerator to order at least two
    when the prime is absent from the von Staudt–Clausen correction. -/
private theorem square_dvd_num {n : ℕ} (hp5 : 5 ≤ p) (hn : 4 ≤ n) (he : Even n)
    (hpn : p ^ 2 ∣ n) (hdiv : ¬ (p - 1) ∣ n) :
    p ^ 2 ∣ (bernoulli n).num.natAbs := by
  obtain ⟨c, hc, hcn⟩ := exists_c (p := p) hdiv
  let N := p ^ 2
  have hN : 0 < N := pow_pos hp.out.pos _
  have hcop : c.Coprime N := (hp.out.coprime_iff_not_dvd.mpr hc).symm.pow_right _
  have hmod (i : ℕ) : (N : ℤ) ^ 2 ∣ ((c : ℤ) * i) ^ n - ((c * i % N : ℕ) : ℤ) ^ n := by
    have hcm : (c : ℤ) * i = ((c * i % N : ℕ) : ℤ) + N * ((c * i / N : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div (c * i) N).symm
    obtain ⟨e, heq⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
    obtain ⟨A, hA⟩ := binom_two ((c * i % N : ℕ) : ℤ) N ((c * i / N : ℕ) : ℤ) e
    obtain ⟨B, hB⟩ := hpn
    have hB' : (e : ℤ) + 1 = (N : ℤ) * B := by exact_mod_cast heq.symm.trans hB
    rw [hcm, heq, hA, hB']
    refine ⟨(B : ℤ) * ((c * i / N : ℕ) : ℤ) * ((c * i % N : ℕ) : ℤ) ^ e + A, ?_⟩
    ring
  let S : ℤ := ∑ i ∈ range N, (i : ℤ) ^ n
  have hS : (N : ℤ) ^ 2 ∣ ((c : ℤ) ^ n - 1) * S := by
    unfold S
    rw [sub_mul, one_mul, Finset.mul_sum,
      ← perm_sum hN hcop (fun i => (i : ℤ) ^ n), ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_pow]
    exact hmod i
  have hS₄ : V p 4 (((c : ℤ) ^ n - 1) * S : ℤ) := by
    apply V.dvd (p := p) (k := 4)
    simpa only [N, Nat.cast_pow, ← pow_mul] using hS
  have hS₄' : V p 4 (S : ℚ) := by
    unfold V at *
    rwa [Int.cast_mul, padicNorm.mul, (padicNorm.int_eq_one_iff _).mpr hcn, one_mul] at hS₄
  have hsum : V p 4 (∑ i ∈ range N, (i : ℚ) ^ n) := by
    simpa only [S, Int.cast_sum, Int.cast_pow, Int.cast_natCast] using hS₄'
  have herror := V.sum_pow_sub hp5 hn he ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hpn)
  have hprod : V p 4 ((N : ℚ) * bernoulli n) := by
    simpa only [N, sub_sub_cancel] using hsum.sub herror
  have hquot := V.div_nat hN.ne' hprod
  have hval : padicValNat p N = 2 := padicValNat.prime_pow 2
  rw [hval, show (4 : ℤ) - (2 : ℕ) = 2 by norm_num] at hquot
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [mul_div_cancel_left₀ _ hN'] at hquot
  have hnum := V.mul_int hquot (V.int (p := p) (bernoulli n).den)
  simp only [Int.cast_natCast, Rat.mul_den_eq_num] at hnum
  apply Int.natCast_dvd.mp
  rw [padicNorm.dvd_iff_norm_le]
  exact hnum

end BernoulliDivisibility

-- The denominator-prime argument is adapted from RegularPrimes.infinitude_of_irregularprimes.
private theorem not_dvd_num {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hdiv : p - 1 ∣ 2 * m) :
    ¬ p ∣ (bernoulli (2 * m)).num.natAbs := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  let S := (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by
    have := Nat.le_of_dvd (by omega : 0 < 2 * m) hdiv
    omega), hp, hdiv⟩
  have hb : Rat.padicValuation p (bernoulli (2 * m)) ≤ 1 :=
    Rat.padicValuation_le_one_iff.mpr fun hd =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd (bernoulli (2 * m)).reduced
  have hrest : Rat.padicValuation p (∑ q ∈ S.erase p, (1 : ℚ) / q) ≤ 1 := by
    apply (Rat.padicValuation p).map_sum_le
    intro q hq
    obtain ⟨hne, hS⟩ := mem_erase.mp hq
    have hprime := (mem_filter.mp hS).2.1
    apply Rat.padicValuation_le_one_iff.mpr
    simpa [hprime.ne_zero] using
      (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hprime).mpr hne.symm))
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  change (z : ℚ) = bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / q at hz
  rw [← add_sum_erase _ _ hpS] at hz
  have heq : (1 : ℚ) / p = (z : ℚ) - bernoulli (2 * m) - ∑ q ∈ S.erase p, (1 : ℚ) / q := by
    linarith
  have hval : Rat.padicValuation p ((1 : ℚ) / p) ≤ 1 := by
    rw [heq]
    exact (Rat.padicValuation p).map_sub_le
      ((Rat.padicValuation p).map_sub_le (Int.padicValuation_le_one p z) hb) hrest
  have := Rat.padicValuation_le_one_iff.mp hval
  have hself : ¬ p ∣ p := by
    simpa only [one_div, Rat.den_inv_of_ne_zero (show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero),
      Rat.num_natCast, Int.natAbs_natCast] using this
  exact hself dvd_rfl

open S_oeis_a097704

private theorem unitarySigma_mul {a b : ℕ} (h : a.Coprime b) :
    unitarySigma (a * b) = unitarySigma a * unitarySigma b := by
  classical
  rw [unitarySigma, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  unfold unitarySigma
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hz : b.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact fun hb => Finset.disjoint_left.mp h.disjoint_primeFactors hp hb
    simp [Nat.factorization_mul_apply_of_coprime h, hz]
  · apply prod_congr rfl
    intro p hp
    have hz : a.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact fun ha => Finset.disjoint_left.mp h.disjoint_primeFactors ha hp
    simp [Nat.factorization_mul_apply_of_coprime h, hz]

private theorem sigma_ne_unitary_iff {m : ℕ} (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 m ≠ unitarySigma m ↔ ¬ Squarefree m := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm,
    unitarySigma, Nat.squarefree_iff_factorization_le_one hm]
  simp only [mul_one]
  have hpos : ∀ p ∈ m.primeFactors, 0 < m.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  have hsum (p e : ℕ) (he : 0 < e) :
      1 + p ^ e ≤ ∑ j ∈ range (e + 1), p ^ j := by
    rw [sum_range_succ]
    have h := Finset.single_le_sum (f := fun j : ℕ => p ^ j)
      (fun j (_ : j ∈ range e) => Nat.zero_le _) (mem_range.mpr he)
    simpa using Nat.add_le_add_right h (p ^ e)
  constructor
  · intro hn h
    apply hn
    apply prod_congr rfl
    intro p hp
    rw [show m.factorization p = 1 from le_antisymm (h p) (hpos p hp)]
    simp [sum_range_succ]
  · intro hn
    push Not at hn
    obtain ⟨p, hp⟩ := hn
    have hp' : p ∈ m.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    apply Ne.symm
    apply ne_of_lt
    apply Finset.prod_lt_prod
    · intro p _
      positivity
    · exact fun q hq => hsum q _ (hpos q hq)
    · refine ⟨p, hp', ?_⟩
      rw [sum_range_succ, Nat.add_lt_add_iff_right]
      have h := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : ℕ => p ^ j) (range_mono (show 2 ≤ m.factorization p by omega))
        (fun j _ _ => Nat.zero_le _)
      have hp0 := (Nat.prime_of_mem_primeFactors hp').pos
      simp [sum_range_succ] at h
      omega

private theorem coprime_six_iff (k : ℕ) :
    (2 * k + 1).Coprime 6 ↔ k % 3 ≠ 1 := by
  have hh := Nat.coprime_mul_iff_right (k := 2 * k + 1) (m := 2) (n := 3)
  change (2 * k + 1).Coprime 6 ↔ _ at hh
  rw [hh, @Nat.coprime_comm (2 * k + 1) 2, @Nat.coprime_comm (2 * k + 1) 3,
    (by decide : Nat.Prime 2).coprime_iff_not_dvd, (by decide : Nat.Prime 3).coprime_iff_not_dvd]
  omega

private theorem unitarySigma_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    unitarySigma (p ^ a) = 1 + p ^ a := by
  simp [unitarySigma, Nat.primeFactors_prime_pow ha hp, hp.factorization_pow]

private theorem membership (k : ℕ) : inA097704 k ↔ eligible (2 * k + 1) := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h108eq : 108 = 2 ^ 2 * 3 ^ 3 := by decide
  have hcop : (2 ^ 2 : ℕ).Coprime (3 ^ 3) := by decide
  have hunitary : unitarySigma 108 = 140 := by
    rw [h108eq, unitarySigma_mul hcop, unitarySigma_prime_pow h2 (by decide),
      unitarySigma_prime_pow h3 (by decide)]
    norm_num
  have hbase : ArithmeticFunction.sigma 1 108 = 2 * unitarySigma 108 := by
    rw [hunitary, h108eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_apply_prime_pow h2, ArithmeticFunction.sigma_apply_prime_pow h3]
    norm_num [sum_range_succ]
  unfold inA097704 eligible
  rw [← coprime_six_iff]
  apply and_congr_right
  intro hc
  have h108 : Nat.Coprime 108 (2 * k + 1) := by
    have h2 := hc.symm.of_dvd_left (show 2 ∣ 6 by decide)
    have h3 := hc.symm.of_dvd_left (show 3 ∣ 6 by decide)
    exact (h2.pow_left 2).mul_left (h3.pow_left 3)
  rw [show 216 * k + 108 = 108 * (2 * k + 1) by omega,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h108, unitarySigma_mul h108,
    hbase, ← Nat.mul_assoc]
  have hpositive : 0 < 2 * unitarySigma 108 := by rw [hunitary]; decide
  simp only [Nat.mul_right_inj hpositive.ne', ne_eq]
  exact sigma_ne_unitary_iff (by omega)

private theorem nonsquarefree {m : ℕ} : ¬ Squarefree m ↔ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  simp only [pow_two]

private theorem good_of_square {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m)
    (hs : p ^ 2 ∣ m) (hc : ¬ (p - 1) ∣ 2 * m) : numeratorGood m := by
  let : Fact p.Prime := ⟨hp⟩
  apply nonsquarefree.mpr
  exact ⟨p, hp, Nat.dvd_gcd hs
    (square_dvd_num hp5 (by omega) ⟨m, by omega⟩ (dvd_mul_of_dvd_right hs 2) hc)⟩

private theorem mem_source {b : Bool} {K k : ℕ} : k ∈ sourceBelow b K ↔
    k < K ∧ eligible (2 * k + 1) ∧ (if b then numeratorGood (2 * k + 1)
      else ¬ numeratorGood (2 * k + 1)) := by
  classical
  simp only [sourceBelow, mem_filter, mem_range, membership]

private theorem prime_at_least_five {p m : ℕ} (hp : p.Prime) (hc : m.Coprime 6)
    (hd : p ∣ m) : 5 ≤ p := by
  have hp6 := hc.of_dvd_left hd
  have hp2 := hp.two_le
  by_contra! h
  interval_cases p <;> (try norm_num at hp) <;> norm_num [Nat.coprime_iff_gcd_eq_one] at hp6

private theorem exception_divisor {k : ℕ} (he : eligible (2 * k + 1))
    (hb : ¬ numeratorGood (2 * k + 1)) :
    ∃ p ≥ 11, p ≤ 2 * k + 1 ∧ p ^ 2 * (p - 1) ∣ 2 * (2 * k + 1) := by
  obtain ⟨p, hp, hs⟩ := nonsquarefree.mp he.2
  have hd : p ∣ 2 * k + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  have hp5 := prime_at_least_five hp he.1 hd
  have hple := Nat.le_of_dvd (by omega : 0 < 2 * k + 1) hd
  have hm : 2 ≤ 2 * k + 1 := by omega
  have hden : (p - 1) ∣ 2 * (2 * k + 1) := by
    by_contra hc
    exact hb (good_of_square hp hp5 hm hs hc)
  have hp11 : 11 ≤ p := by
    have hk3 := (coprime_six_iff k).mp he.1
    by_contra! hh
    interval_cases p <;> (try norm_num at hp) <;> norm_num at hden <;> omega
  have hp_cop : p.Coprime (p - 1) := by
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ p)).mpr (Nat.coprime_one_right p)
  exact ⟨p, hp11, hple, (hp_cop.pow_left 2).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right hs 2) hden⟩

private theorem card_dvd_double (K : ℕ) {d : ℕ} (hd : 0 < d) :
    ((range K).filter (fun k => d ∣ 2 * (2 * k + 1))).card ≤ 4 * K / d := by
  classical
  rw [← Nat.sub_zero (4 * K / d), ← Nat.card_Ioc]
  refine card_le_card_of_injOn (fun k => 2 * (2 * k + 1) / d) ?_ ?_
  · intro k hk
    obtain ⟨hk, hdk⟩ := mem_filter.mp hk
    apply mem_Ioc.mpr
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd,
      Nat.div_le_div_right (by simp only [mem_range] at hk; omega)⟩
  · intro x hx y hy he
    have h₁ := Nat.div_mul_cancel (mem_filter.mp hx).2
    have h₂ := Nat.div_mul_cancel (mem_filter.mp hy).2
    change 2 * (2 * x + 1) / d = 2 * (2 * y + 1) / d at he
    rw [he] at h₁
    omega

private theorem sum_telescopes (f : ℕ → ℚ) (L : ℕ) :
    (∑ j ∈ range L, (f j - f (j + 1))) = f 0 - f L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_range_succ, ih]
      ring

-- Every exception is counted by a multiple of `p^2 * (p - 1)` among the values `2 * (2 * k + 1)`.
-- The reciprocal bounds telescope by taking differences of consecutive inverse squares.
private theorem exception_upper (K : ℕ) : ((sourceBelow false K).card : ℚ) ≤ K / 50 := by
  classical
  let d (j : ℕ) := (j + 11) ^ 2 * (j + 10)
  let family (j : ℕ) := (range K).filter (fun k => d j ∣ 2 * (2 * k + 1))
  have hsub : sourceBelow false K ⊆ (range (2 * K)).biUnion family := by
    intro k hk
    obtain ⟨hK, he, hb⟩ := mem_source.mp hk
    obtain ⟨p, hp, hple, hdiv⟩ := exception_divisor he hb
    refine mem_biUnion.mpr ⟨p - 11, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr hK, ?_⟩⟩
    simpa [d, show p - 11 + 11 = p by omega, show p - 11 + 10 = p - 1 by omega] using hdiv
  have hcount : ((sourceBelow false K).card : ℚ) ≤ ∑ j ∈ range (2 * K), ((family j).card : ℚ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le : _ ≤ ∑ j ∈ range (2 * K), (family j).card)
  let f (j : ℕ) : ℚ := 1 / ((j : ℚ) + 10) ^ 2
  have hterm (j : ℕ) : ((family j).card : ℚ) ≤ 2 * (K : ℚ) * (f j - f (j + 1)) := by
    have hd : 0 < d j := by dsimp [d]; positivity
    have hh : ((family j).card : ℚ) ≤ ((4 * K / d j : ℕ) : ℚ) := by
      exact_mod_cast card_dvd_double K hd
    refine hh.trans (Nat.cast_div_le.trans ?_)
    push_cast
    have hj : (0 : ℚ) ≤ j := by positivity
    have hK : (0 : ℚ) ≤ K := by positivity
    dsimp [d, f]
    push_cast
    field_simp
    nlinarith
  calc
    _ ≤ ∑ j ∈ range (2 * K), 2 * (K : ℚ) * (f j - f (j + 1)) :=
      hcount.trans (sum_le_sum fun j _ => hterm j)
    _ = 2 * (K : ℚ) * (f 0 - f (2 * K)) := by rw [← mul_sum, sum_telescopes]
    _ ≤ K / 50 := by
      have hnonneg : 0 ≤ f (2 * K) := by dsimp [f]; positivity
      have hc : f 0 = 1 / 100 := by norm_num [f]
      rw [hc]
      nlinarith

-- Both progressions consist of eligible terms with 25 dividing `2 * k + 1`.
private theorem good_lower (K : ℕ) : 2 * (K / 75) ≤ (sourceBelow true K).card := by
  classical
  let s := range (K / 75) ×ˢ ({12, 62} : Finset ℕ)
  have hcard : s.card = 2 * (K / 75) := by simp [s, card_product, mul_comm]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x : ℕ × ℕ => 75 * x.1 + x.2) ?_ ?_
  · rintro ⟨j, a⟩ h
    obtain ⟨hj, ha⟩ := mem_product.mp h
    rw [mem_range] at hj
    have hKa := Nat.div_mul_le_self K 75
    have ha' : a = 12 ∨ a = 62 := by simpa using ha
    change 75 * j + a ∈ sourceBelow true K
    apply mem_source.mpr
    have ha₆₂ : a ≤ 62 := by rcases ha' with rfl | rfl <;> decide
    have hcop : (2 * (75 * j + a) + 1).Coprime 6 := by
      rw [coprime_six_iff]
      rcases ha' with rfl | rfl <;> omega
    have hs : 5 ^ 2 ∣ 2 * (75 * j + a) + 1 := by
      rcases ha' with rfl | rfl <;> omega
    refine ⟨by omega, ⟨hcop, nonsquarefree.mpr ⟨5, by decide, hs⟩⟩, ?_⟩
    exact good_of_square (by decide : Nat.Prime 5) (by decide) (by omega) hs (by omega)
  · rintro ⟨j, a⟩ h ⟨i, b⟩ h' he
    obtain ⟨_, ha⟩ := mem_product.mp h
    obtain ⟨_, hb⟩ := mem_product.mp h'
    have ha' : a = 12 ∨ a = 62 := by simpa using ha
    have hb' : b = 12 ∨ b = 62 := by simpa using hb
    change 75 * j + a = 75 * i + b at he
    apply Prod.ext <;> omega

private theorem coprime_six_mul_add_one (j : ℕ) : (6 * j + 1).Coprime 6 := by simp

private theorem card_dvd_six_mul_add_one (J d : ℕ) :
    ((range J).filter (fun j => d ∣ 6 * j + 1)).card ≤ J / d + 1 := by
  classical
  rw [← card_range (J / d + 1)]
  refine card_le_card_of_injOn (fun j => j / d) ?_ ?_
  · intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
  · intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hcop := (coprime_six_mul_add_one x).of_dvd_left hx'
    have h := (Nat.modEq_zero_iff_dvd.mpr hx').trans (Nat.modEq_zero_iff_dvd.mpr hy').symm
    have hm := Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h)
    change x % d = y % d at hm
    change x / d = y / d at hxy
    have hdx := Nat.mod_add_div x d
    rw [hm, hxy, Nat.mod_add_div] at hdx
    exact hdx.symm

private theorem cofactor_is_exception {t : ℕ} (ht : 0 < t) (hfree : Squarefree t)
    (hfive : ¬ 5 ∣ t) : ¬ numeratorGood (605 * t) := by
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hfree' : Squarefree (5 * t) :=
    (Nat.squarefree_mul (hp5.coprime_iff_not_dvd.mpr hfive)).mpr ⟨hp5.squarefree, hfree⟩
  intro hg
  obtain ⟨p, hp, hsq⟩ := nonsquarefree.mp hg
  obtain ⟨hm, hn⟩ := Nat.dvd_gcd_iff.mp hsq
  by_cases hp' : p = 11
  · subst p
    have hd : 11 - 1 ∣ 2 * (605 * t) := by omega
    exact not_dvd_num hp11 (by omega) hd ((dvd_pow_self 11 (by decide : 2 ≠ 0)).trans hn)
  · have hc : (p ^ 2).Coprime (11 ^ 2) :=
      (((Nat.coprime_primes hp hp11).mpr hp').pow_left 2).pow_right 2
    have hd : p ^ 2 ∣ 11 ^ 2 * (5 * t) := by simpa [← Nat.mul_assoc] using hm
    exact (nonsquarefree.mpr ⟨p, hp, hc.dvd_of_dvd_mul_left hd⟩) hfree'

private theorem square_count_bound (J : ℕ) :
    let squares := fun i : ℕ => (range J).filter (fun j => (i + 7) ^ 2 ∣ 6 * j + 1)
    (((range (J / 7 + 1)).biUnion squares).card : ℚ) ≤ J / 6 + J / 7 + 1 := by
  classical
  dsimp only
  let P := J / 7 + 1
  let squares (i : ℕ) := (range J).filter (fun j => (i + 7) ^ 2 ∣ 6 * j + 1)
  change (((range P).biUnion squares).card : ℚ) ≤ _
  let f (i : ℕ) : ℚ := 1 / ((i : ℚ) + 6)
  have hc : (((range P).biUnion squares).card : ℚ) ≤ ∑ i ∈ range P, ((squares i).card : ℚ) := by
    exact_mod_cast (card_biUnion_le : _ ≤ ∑ i ∈ range P, (squares i).card)
  have hterm (i : ℕ) : ((squares i).card : ℚ) ≤ (J : ℚ) * (f i - f (i + 1)) + 1 := by
    have hin : ((squares i).card : ℚ) ≤ ((J / (i + 7) ^ 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast card_dvd_six_mul_add_one J ((i + 7) ^ 2)
    refine hin.trans (add_le_add_left (Nat.cast_div_le.trans ?_) _)
    dsimp [f]
    push_cast
    have hi : (0 : ℚ) ≤ i := by positivity
    have hJ : (0 : ℚ) ≤ J := by positivity
    field_simp
    nlinarith
  calc
    _ ≤ ∑ i ∈ range P, ((J : ℚ) * (f i - f (i + 1)) + 1) :=
      hc.trans (sum_le_sum fun i _ => hterm i)
    _ = (J : ℚ) * (f 0 - f P) + P := by
      rw [sum_add_distrib, ← mul_sum, sum_telescopes]
      simp
    _ ≤ J / 6 + J / 7 + 1 := by
      have hP : (P : ℚ) ≤ (J : ℚ) / 7 + 1 := by
        dsimp [P]
        push_cast
        exact add_le_add_left Nat.cast_div_le _
      have hnonneg : 0 ≤ f P := by dsimp [f]; positivity
      have hf : f 0 = 1 / 6 := by norm_num [f]
      have hmul := mul_nonneg (show (0 : ℚ) ≤ J by positivity) hnonneg
      rw [hf]
      linarith

private theorem enough_cofactors (J : ℕ) (hJ : 333 ≤ J) :
    2 * J ≤ 5 * ((range J).filter (fun j => Squarefree (6 * j + 1) ∧ ¬ 5 ∣ 6 * j + 1)).card := by
  classical
  let good (j : ℕ) := Squarefree (6 * j + 1) ∧ ¬ 5 ∣ 6 * j + 1
  let multiples := (range J).filter (fun j => 5 ∣ 6 * j + 1)
  let squares (i : ℕ) := (range J).filter (fun j => (i + 7) ^ 2 ∣ 6 * j + 1)
  let union := (range (J / 7 + 1)).biUnion squares
  have hsub : (range J).filter (fun j => ¬ good j) ⊆ multiples ∪ union := by
    intro j hj
    obtain ⟨hj, hbad⟩ := mem_filter.mp hj
    rw [mem_union]
    by_cases h5 : 5 ∣ 6 * j + 1
    · exact Or.inl (mem_filter.mpr ⟨hj, h5⟩)
    · right
      have hn : ¬ Squarefree (6 * j + 1) := fun hs => hbad ⟨hs, h5⟩
      obtain ⟨p, hp, hs⟩ := nonsquarefree.mp hn
      have hd : p ∣ 6 * j + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
      have hp5 := prime_at_least_five hp (coprime_six_mul_add_one j) hd
      have hp7 : 7 ≤ p := by
        by_contra! h
        interval_cases p <;> first | exact h5 hd | norm_num at hp
      have hp2 := Nat.le_of_dvd (by omega : 0 < 6 * j + 1) hs
      have hpJ : p ≤ J / 7 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 7)]
        by_cases hp42 : 42 ≤ p
        · have hh := Nat.mul_le_mul_right p hp42
          have hj' := mem_range.mp hj
          nlinarith
        · omega
      refine mem_biUnion.mpr ⟨p - 7, mem_range.mpr (by omega), mem_filter.mpr ⟨hj, ?_⟩⟩
      simpa [show p - 7 + 7 = p by omega] using hs
  have hmult : (multiples.card : ℚ) ≤ J / 5 + 1 := by
    have hc : (multiples.card : ℚ) ≤ ((J / 5 : ℕ) : ℚ) + 1 := by
      exact_mod_cast card_dvd_six_mul_add_one J 5
    exact hc.trans (add_le_add_left Nat.cast_div_le _)
  have hsquares : (union.card : ℚ) ≤ J / 6 + J / 7 + 1 := square_count_bound J
  have hcover : (((range J).filter (fun j => ¬ good j)).card : ℚ) ≤
      (multiples.card : ℚ) + union.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hsplit : (((range J).filter good).card : ℚ) +
      ((range J).filter (fun j => ¬ good j)).card = J := by
    exact_mod_cast (by simpa only [card_range] using
      (card_filter_add_card_filter_not (s := range J) good) :
      ((range J).filter good).card + ((range J).filter (fun j => ¬ good j)).card = J)
  have hJ' : (333 : ℚ) ≤ J := by exact_mod_cast hJ
  have hresult : 2 * (J : ℚ) ≤ 5 * (((range J).filter good).card : ℚ) := by
    linarith
  exact_mod_cast hresult

-- For a squarefree cofactor `6 * j + 1` prime to 5, the only squared prime
-- in `605 * (6 * j + 1)` is 11, a denominator prime.
private theorem exception_lower (K : ℕ) (hK : 605000 ≤ K) :
    K ≤ 5000 * (sourceBelow false K).card := by
  classical
  let J := K / 1815
  let s := (range J).filter (fun j => Squarefree (6 * j + 1) ∧ ¬ 5 ∣ 6 * j + 1)
  have hJ : 333 ≤ J := by dsimp [J]; omega
  have hs : 2 * J ≤ 5 * s.card := enough_cofactors J hJ
  have hcount : s.card ≤ (sourceBelow false K).card := by
    refine card_le_card_of_injOn (fun j => 1815 * j + 302) ?_ ?_
    · intro j hj
      change 1815 * j + 302 ∈ sourceBelow false K
      apply mem_source.mpr
      obtain ⟨hj, hf, h5⟩ := mem_filter.mp hj
      have hj' := mem_range.mp hj
      have hK' : 1815 * j + 302 < K := by dsimp [J] at hj'; omega
      have heq : 2 * (1815 * j + 302) + 1 = 605 * (6 * j + 1) := by omega
      refine ⟨hK', ?_⟩
      rw [heq]
      have hc : (605 : ℕ).Coprime 6 := by decide
      have hfree : ¬ Squarefree (605 * (6 * j + 1)) :=
        nonsquarefree.mpr ⟨11, by decide, dvd_mul_of_dvd_left (by decide) _⟩
      exact ⟨⟨hc.mul_left (coprime_six_mul_add_one j), hfree⟩,
        cofactor_is_exception (by omega) hf h5⟩
    · intro x _ y _ hxy
      change 1815 * x + 302 = 1815 * y + 302 at hxy
      omega
  dsimp [J] at hs hJ
  omega

end OMA.A097704Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a097704.main := by
  open OMA.A097704Proof in
  constructor
  · intro K hK
    have hbad := exception_upper K
    have hgood : (2 : ℚ) * ((K / 75 : ℕ) : ℚ) ≤ (S_oeis_a097704.sourceBelow true K).card := by
      exact_mod_cast good_lower K
    have hfloor : (K : ℚ) < 75 * ((K / 75 : ℕ) : ℚ) + 75 := by
      exact_mod_cast (by omega : K < 75 * (K / 75) + 75)
    have hK' : (50000000 : ℚ) ≤ K := by exact_mod_cast hK
    have hstrict : ((S_oeis_a097704.sourceBelow false K).card : ℚ) <
        (S_oeis_a097704.sourceBelow true K).card := by linarith
    exact_mod_cast hstrict
  · exact exception_lower
