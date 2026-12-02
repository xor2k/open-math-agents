import OMAStatements.S_oeis_a329343

open OMA.S_oeis_a329343

namespace OMA.OeisA329343

private noncomputable abbrev primeAt : ℕ → ℕ := Nat.nth Nat.Prime

private theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem place_zero : placeValue 0 = 1 := by
  simp [placeValue]

private theorem place_succ (i : ℕ) : placeValue (i + 1) = placeValue i * primeAt i := by
  simp [placeValue, Finset.prod_range_succ]

private theorem place_pos (i : ℕ) : 0 < placeValue i := by
  exact Finset.prod_pos fun j _ => (primeAt_prime j).pos

private theorem pow_le_place (i : ℕ) : 2 ^ i ≤ placeValue i := by
  simpa [placeValue] using
    (Finset.prod_le_prod' (s := Finset.range i) (f := fun _ => 2)
      (g := primeAt) fun j _ => (primeAt_prime j).two_le)

private theorem place_mono : Monotone placeValue := by
  apply monotone_nat_of_le_succ
  intro i
  rw [place_succ]
  exact Nat.le_mul_of_pos_right _ (primeAt_prime i).pos

private theorem place_eq_primorial (i : ℕ) :
    placeValue (i + 1) = primorial (primeAt i) := by
  classical
  let e : ℕ ↪ ℕ := ⟨primeAt, primeAt_strictMono.injective⟩
  have he : (Finset.range (i + 1)).map e = Nat.primesLE (primeAt i) := by
    ext p
    rw [Finset.mem_map, Nat.mem_primesLE]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨primeAt_strictMono.monotone (by simpa using hj), primeAt_prime j⟩
    · rintro ⟨hle, hp⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
      apply Finset.mem_range.mpr
      have h : primeAt (Nat.count Nat.Prime p) ≤ primeAt i := by
        simpa only [primeAt, Nat.nth_count hp] using hle
      exact Nat.lt_succ_of_le (primeAt_strictMono.le_iff_le.mp h)
  rw [primorial_eq_prod_primesLE, ← he, Finset.prod_map]
  rfl

private theorem inflate_one : inflate 1 = 1 := by
  simp [inflate]

private theorem inflate_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    inflate (a * b) = inflate a * inflate b := by
  unfold inflate
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ => pow_add _)]

private theorem inflate_prime {p : ℕ} (hp : p.Prime) : inflate p = primorial p := by
  rw [inflate, hp.factorization,
    Finsupp.prod_single_index (h := fun p e : ℕ => primorial p ^ e) (pow_zero _), pow_one]

private theorem inflate_two_pow (a : ℕ) : inflate (2 ^ a) = 2 ^ a := by
  induction a with
  | zero => simpa using inflate_one
  | succ a ih =>
    rw [pow_succ, inflate_mul (by positivity) (by decide), ih,
      inflate_prime Nat.prime_two, primorial_two]

/-- Replacing one prime factor by the preceding prime (or replacing 2 by 1)
divides the inflated number by precisely that factor. -/
private theorem smaller_inflate {n : ℕ} (hn : 1 < n) :
    ∃ k p : ℕ, 0 < k ∧ k < n ∧ primorial p ∣ inflate n ∧ inflate n = inflate k * p := by
  obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have ha : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hn
  have hinflate : inflate (p * a) = primorial p * inflate a := by
    rw [inflate_mul hp.ne_zero ha.ne', inflate_prime hp]
  have hdvd : primorial p ∣ inflate (p * a) := by
    rw [hinflate]
    exact dvd_mul_right _ _
  obtain ⟨r, hr⟩ : ∃ r, primeAt r = p := ⟨_, Nat.nth_count hp⟩
  cases r with
  | zero =>
    have hp2 : p = 2 := by simpa [primeAt] using hr.symm
    refine ⟨a, p, ha, ?_, hdvd, ?_⟩
    · rw [hp2, two_mul]
      exact Nat.lt_add_of_pos_right ha
    · rw [hinflate, hp2, primorial_two, mul_comm]
  | succ r =>
    have hlt : primeAt r < p := hr ▸ primeAt_strictMono (Nat.lt_succ_self r)
    refine ⟨primeAt r * a, p, Nat.mul_pos (primeAt_prime r).pos ha, (Nat.mul_lt_mul_right ha).2 hlt,
      hdvd, ?_⟩
    have hprimorial : primorial p = primorial (primeAt r) * p := by
      rw [← hr, ← place_eq_primorial (r + 1), place_succ, place_eq_primorial]
    rw [hinflate, inflate_mul (primeAt_prime r).ne_zero ha.ne', inflate_prime (primeAt_prime r),
      hprimorial]
    ac_rfl

private theorem mem_support_of_digit {i x : ℕ}
    (h : (x / placeValue i) % primeAt i ≠ 0) : i ∈ support x := by
  have hi : placeValue i ≤ x := by
    by_contra! hlt
    simp [Nat.div_eq_of_lt hlt] at h
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) ((pow_le_place i).trans hi))), h⟩

private theorem place_le_of_mem_support {i x : ℕ} (h : i ∈ support x) :
    placeValue i ≤ x := by
  by_contra! hlt
  exact (Finset.mem_filter.mp h).2 (by simp [Nat.div_eq_of_lt hlt])

private theorem next_place_not_dvd {i x : ℕ} (h : i ∈ support x) :
    ¬ placeValue (i + 1) ∣ x := by
  intro hd
  rw [place_succ] at hd
  obtain ⟨b, rfl⟩ := hd
  apply (Finset.mem_filter.mp h).2
  rw [mul_assoc, Nat.mul_div_cancel_left _ (place_pos i)]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)

/-- The first place whose successor does not divide the number has a nonzero digit. -/
private theorem exists_low_digit {x j : ℕ} (h : ¬ placeValue (j + 1) ∣ x) :
    ∃ b ≤ j, b ∈ support x := by
  let hex : ∃ b, ¬ placeValue (b + 1) ∣ x := ⟨j, h⟩
  have hd : placeValue (Nat.find hex) ∣ x := by
    cases hb : Nat.find hex with
    | zero => simp [place_zero]
    | succ t =>
      exact not_not.mp (Nat.find_min hex (m := t) (by omega))
  refine ⟨Nat.find hex, Nat.find_min' hex h, mem_support_of_digit ?_⟩
  intro hz
  apply Nat.find_spec hex
  rw [place_succ]
  exact Nat.mul_dvd_of_dvd_div hd (Nat.dvd_iff_mod_eq_zero.mpr hz)

/-- The last place at most the number has a nonzero digit. -/
private theorem exists_high_digit {x i : ℕ} (h : placeValue i ≤ x) :
    ∃ t, i ≤ t ∧ t ∈ support x := by
  let hex : ∃ t, x < placeValue (t + 1) := ⟨Nat.log 2 x,
    (Nat.lt_pow_succ_log_self (by decide) x).trans_le (pow_le_place _)⟩
  let t := Nat.find hex
  have ht : x < placeValue (t + 1) := Nat.find_spec hex
  have hle : i ≤ t := by
    by_contra! hlt
    exact (not_lt_of_ge ((place_mono (Nat.succ_le_of_lt hlt)).trans h)) ht
  have htx : placeValue t ≤ x := by
    cases hb : t with
    | zero => simpa [place_zero] using (place_mono (Nat.zero_le i)).trans h
    | succ u =>
      exact Nat.le_of_not_gt (Nat.find_min hex (m := u) (show u < t by omega))
  refine ⟨t, hle, mem_support_of_digit ?_⟩
  have hd : x / placeValue t < primeAt t := by
    apply (Nat.div_lt_iff_lt_mul (place_pos t)).2
    simpa [place_succ, mul_comm] using ht
  rw [Nat.mod_eq_of_lt hd]
  exact (Nat.div_pos htx (place_pos t)).ne'

private theorem sub_le_spread {n i j : ℕ}
    (hi : i ∈ support (inflate n)) (hj : j ∈ support (inflate n)) :
    i - j ≤ spread n := by
  unfold spread
  exact Finset.le_sup (f := fun p : ℕ × ℕ => p.1 - p.2)
    (b := (i, j)) (Finset.mem_product.mpr ⟨hi, hj⟩)

private theorem spread_one : spread 1 = 0 := by
  simp [spread, support, inflate_one]
  omega

/-- Every positive spread can be approached from a smaller positive index
with a loss of at most one. -/
private theorem spread_step {n : ℕ} (hn : 0 < n) (hs : 0 < spread n) :
    ∃ k, 0 < k ∧ k < n ∧ spread n ≤ spread k + 1 := by
  have hn' : 1 < n := by
    by_contra! h
    have : n = 1 := by omega
    simp [this, spread_one] at hs
  obtain ⟨k, p, hk, hkn, hp, heq⟩ := smaller_inflate hn'
  refine ⟨k, hk, hkn, ?_⟩
  let s := (support (inflate n)).product (support (inflate n))
  have hne : s.Nonempty := by
    by_contra! h
    change 0 < s.sup (fun c => c.1 - c.2) at hs
    simp [h] at hs
  obtain ⟨⟨i, j⟩, hij, he⟩ := Finset.exists_mem_eq_sup s hne (fun c => c.1 - c.2)
  change spread n = i - j at he
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hji : j < i := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hpq : p ≤ primeAt r := by
    by_contra! hlt
    apply next_place_not_dvd hj
    rw [place_eq_primorial]
    exact (primorial_dvd_primorial
      ((primeAt_strictMono.monotone (show j ≤ r by omega)).trans hlt.le)).trans hp
  have htop : placeValue r ≤ inflate k := by
    have hb := place_le_of_mem_support hi
    rw [Nat.succ_eq_add_one, place_succ, heq] at hb
    by_contra! hlt
    exact (not_lt_of_ge hb)
      (calc
        inflate k * p ≤ inflate k * primeAt r := Nat.mul_le_mul_left _ hpq
        _ < placeValue r * primeAt r := (Nat.mul_lt_mul_right (primeAt_prime r).pos).2 hlt)
  have hbot : ¬ placeValue (j + 1) ∣ inflate k := by
    intro hd
    exact next_place_not_dvd hj (heq ▸ hd.trans (dvd_mul_right _ _))
  obtain ⟨t, hrt, ht⟩ := exists_high_digit htop
  obtain ⟨b, hbj, hb⟩ := exists_low_digit hbot
  have := sub_le_spread ht hb
  omega

private theorem spread_unbounded (m : ℕ) : ∃ n, 0 < n ∧ m ≤ spread n := by
  let a := placeValue (m + 1)
  have ha : 0 < a := place_pos _
  have htop : placeValue (m + 1) ≤ inflate (2 ^ a) := by
    rw [inflate_two_pow]
    exact Nat.lt_two_pow_self.le
  obtain ⟨t, ht, htd⟩ := exists_high_digit htop
  have hbot : 1 ∈ support (inflate (2 ^ a)) := by
    have hdiv : placeValue 1 ∣ 2 ^ a := by
      rw [show placeValue 1 = 2 by simp [place_succ, place_zero, primeAt]]
      exact dvd_pow_self 2 ha.ne'
    apply mem_support_of_digit
    rw [inflate_two_pow]
    intro hz
    have hbad : placeValue 2 ∣ 2 ^ a := by
      rw [show 2 = 1 + 1 by decide, place_succ]
      exact Nat.mul_dvd_of_dvd_div hdiv (Nat.dvd_iff_mod_eq_zero.mpr hz)
    have hthree : 3 ∣ placeValue 2 := by
      rw [show 2 = 1 + 1 by decide, place_succ, primeAt, Nat.nth_prime_one_eq_three]
      exact dvd_mul_left _ _
    have := Nat.prime_three.dvd_of_dvd_pow (hthree.trans hbad)
    norm_num at this
  have := sub_le_spread htd hbot
  exact ⟨2 ^ a, by positivity, by omega⟩

end OMA.OeisA329343

theorem OMA.solution : type_of% @OMA.S_oeis_a329343.main := by
  intro m
  let hex : ∃ n, 0 < n ∧ m ≤ spread n := OMA.OeisA329343.spread_unbounded m
  let n := Nat.find hex
  have hn : 0 < n ∧ m ≤ spread n := Nat.find_spec hex
  have hmin {k : ℕ} (hk : 0 < k) (hkn : k < n) : spread k < m := by
    exact Nat.lt_of_not_ge fun h => Nat.find_min hex hkn ⟨hk, h⟩
  refine ⟨n, hn.1, le_antisymm ?_ hn.2, fun _ => hmin⟩
  by_contra! h
  obtain ⟨k, hk, hkn, hstep⟩ := OMA.OeisA329343.spread_step hn.1 (by omega)
  have := hmin hk hkn
  omega
