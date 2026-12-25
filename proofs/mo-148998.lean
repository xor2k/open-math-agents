import OMAStatements.S_mo_148998

/-!
Source: https://mathoverflow.net/questions/148998
Credit: @Student, @Kay0k1

Proof of Minkowski's theorem on the triviality of the mod-p kernel (p >= 3)
for finite-order integer matrices and its injectivity corollary.

Scope caveat: Formalizes Minkowski's theorem on finite-order matrices over Z
mod p >= 3. Does not formalize the scheme-theoretic smooth proper model or
Hurwitz bound for algebraic curves of genus >= 2.
-/

open OMA.S_mo_148998

private lemma matMod_eq_one_iff {p n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matMod p n A = 1 ↔ ∀ i j : Fin n, (p : ℤ) ∣ (A - 1) i j := by
  constructor
  · intro h i j
    have hij := congr_arg (fun M : Matrix (Fin n) (Fin n) (ZMod p) => M i j) h
    simp only [matMod, Matrix.map_apply, eq_intCast] at hij
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ZMod p) =
        (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by
      simp [Matrix.one_apply]
    have hsub : (((A - 1) i j : ℤ) : ZMod p) = 0 := by
      rw [Matrix.sub_apply, Int.cast_sub, hij, h1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  · intro h
    ext i j
    simp only [matMod, Matrix.map_apply, eq_intCast]
    have hsub : (((A - 1) i j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at hsub
    rw [hsub]
    simp [Matrix.one_apply]

private lemma matMod_mul (p n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    matMod p n (A * B) = matMod p n A * matMod p n B := by
  ext i j
  simp [matMod, Matrix.mul_apply, map_sum, map_mul]

private lemma matMod_pow (p n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    matMod p n (A ^ k) = (matMod p n A) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [matMod, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, matMod_mul, ih]

private lemma mat_dvd_smul_exists {p n : ℕ} (hp : p.Prime)
    (D : Matrix (Fin n) (Fin n) ℤ)
    (hD_ne : D ≠ 0)
    (hD_dvd : ∀ i j : Fin n, (p : ℤ) ∣ D i j) :
    ∃ (r : ℕ) (B : Matrix (Fin n) (Fin n) ℤ),
      1 ≤ r ∧ D = ((p : ℤ) ^ r) • B ∧ ∃ i j : Fin n, ¬(p : ℤ) ∣ B i j := by
  classical
  have hex : ∃ r : ℕ, ∃ i j : Fin n, ¬((p : ℤ) ^ (r + 1) ∣ D i j) := by
    by_contra hall
    push_neg at hall
    apply hD_ne
    ext i j
    by_contra hne
    have hlt : (D i j).natAbs < p ^ ((D i j).natAbs + 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      calc (D i j).natAbs < 2 ^ (D i j).natAbs := Nat.lt_two_pow_self
        _ ≤ p ^ (D i j).natAbs := Nat.pow_le_pow_left hp2 _
        _ ≤ p ^ ((D i j).natAbs + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hdvd := hall (D i j).natAbs i j
    have hdvd_nat : p ^ ((D i j).natAbs + 1) ∣ (D i j).natAbs := by
      have : ((p ^ ((D i j).natAbs + 1) : ℕ) : ℤ) ∣ D i j := by
        simpa [Int.cast_pow] using hdvd
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr this)
    have hpos : 0 < (D i j).natAbs := Int.natAbs_pos.mpr hne
    exact absurd (Nat.le_of_dvd hpos hdvd_nat) (not_le_of_gt hlt)
  let r := Nat.find hex
  have hr_spec : ∃ i j : Fin n, ¬((p : ℤ) ^ (r + 1) ∣ D i j) := Nat.find_spec hex
  have hr_ge : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_spec
    simp only [zero_add, pow_one] at hr_spec
    obtain ⟨i, j, hij⟩ := hr_spec
    exact hij (hD_dvd i j)
  have hr_dvd : ∀ i j : Fin n, (p : ℤ) ^ r ∣ D i j := by
    intro i j
    have hmin := Nat.find_min hex (show r - 1 < r by omega)
    push_neg at hmin
    have heq : r - 1 + 1 = r := by omega
    rw [← heq]
    exact hmin i j
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => D i j / (p : ℤ) ^ r
  refine ⟨r, B, hr_ge, ?_, ?_⟩
  · ext i j
    simp only [B, Matrix.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hr_dvd i j)).symm
  · obtain ⟨i, j, hij⟩ := hr_spec
    refine ⟨i, j, ?_⟩
    intro hpb
    apply hij
    obtain ⟨c, hc⟩ := hpb
    refine ⟨c, ?_⟩
    have hmul : D i j = (p : ℤ) ^ r * B i j := (Int.mul_ediv_cancel' (hr_dvd i j)).symm
    rw [hmul, hc, pow_succ]
    ring

private lemma minkowski_prime_order {p q n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (A : Matrix (Fin n) (Fin n) ℤ) (hord : A ^ q = 1) (hmod : matMod p n A = 1) :
    A = 1 := by
  by_contra hne
  have hD_ne : A - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hD_dvd : ∀ i j : Fin n, (p : ℤ) ∣ (A - 1) i j := (matMod_eq_one_iff A).mp hmod
  obtain ⟨r, B, hr1, hAB, i₀, j₀, hB_not_dvd⟩ := mat_dvd_smul_exists hp (A - 1) hD_ne hD_dvd
  have hA_eq : A = 1 + ((p : ℤ) ^ r) • B := by
    rw [← hAB]; abel
  have hexp : (1 + ((p : ℤ) ^ r) • B) ^ q =
      ∑ k ∈ Finset.range (q + 1),
        (q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k := by
    have hcomm : Commute (((p : ℤ) ^ r) • B) (1 : Matrix (Fin n) (Fin n) ℤ) :=
      Commute.one_right _
    rw [add_comm, hcomm.add_pow q]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
    ext i j
    simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
  rw [hA_eq, hexp] at hord
  have hq_pos : 1 < q := hq.one_lt
  have hsum_split :
      ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k =
      1 + ((q : ℤ) * (p : ℤ) ^ r) • B +
      ∑ k ∈ Finset.Icc 2 q, (q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k := by
    have hr0 : (0 : ℕ) ∈ Finset.range (q + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hr0]
    have h0term : ((q.choose 0 : ℤ) • (((p : ℤ) ^ r) • B) ^ 0 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      simp
    rw [h0term, add_assoc]
    congr 1
    have hr1_mem : (1 : ℕ) ∈ (Finset.range (q + 1)).erase 0 := by
      simp [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ hr1_mem]
    have h1term : ((q.choose 1 : ℤ) • (((p : ℤ) ^ r) • B) ^ 1 : Matrix (Fin n) (Fin n) ℤ) =
        ((q : ℤ) * (p : ℤ) ^ r) • B := by
      rw [Nat.choose_one_right, pow_one, smul_smul]
    rw [h1term]
    congr 1
    have hset : ((Finset.range (q + 1)).erase 0).erase 1 = Finset.Icc 2 q := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset]
  rw [hsum_split] at hord
  have hzero :
      ((q : ℤ) * (p : ℤ) ^ r) • B =
      -∑ k ∈ Finset.Icc 2 q, (q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k := by
    have h1 := congr_arg (fun M => M - 1) hord
    simp only [sub_self] at h1
    have h2 : ((q : ℤ) * (p : ℤ) ^ r) • B +
        ∑ k ∈ Finset.Icc 2 q, (q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k = 0 := by
      rw [← h1]; abel
    exact eq_neg_of_add_eq_zero_left h2
  have hentry := congr_arg (fun M : Matrix (Fin n) (Fin n) ℤ => M i₀ j₀) hzero
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.sum_apply] at hentry
  have hterm_pow : ∀ k : ℕ,
      (((p : ℤ) ^ r) • B) ^ k = ((p : ℤ) ^ (k * r)) • (B ^ k) := by
    intro k
    rw [smul_pow, ← pow_mul, mul_comm r k]
  by_cases hqp : q = p
  · -- Case q = p: tail is divisible by p^(r + 2)
    subst q
    have hdvd_tail : (p : ℤ) ^ (r + 2) ∣
        ∑ k ∈ Finset.Icc 2 p,
          ((p.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k) i₀ j₀ := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [hterm_pow k]
      simp only [Matrix.smul_apply, smul_eq_mul]
      simp only [Finset.mem_Icc] at hk
      by_cases hkp : k = p
      · subst k
        have hle : r + 2 ≤ p * r := by nlinarith
        have hpow_dvd : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) ^ (p * r) := pow_dvd_pow (p : ℤ) hle
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow_dvd _) _
      · have hchoose : (p : ℤ) ∣ (p.choose k : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
        have hle : r + 1 ≤ k * r := by nlinarith
        have hpow_dvd : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (k * r) := pow_dvd_pow (p : ℤ) hle
        have hmul_dvd : (p : ℤ) * (p : ℤ) ^ (r + 1) ∣ (p.choose k : ℤ) * (p : ℤ) ^ (k * r) :=
          mul_dvd_mul hchoose hpow_dvd
        have hpeq : (p : ℤ) * (p : ℤ) ^ (r + 1) = (p : ℤ) ^ (r + 2) := by
          rw [pow_succ, pow_succ]; ring
        rw [hpeq] at hmul_dvd
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left hmul_dvd _
    have hdvd_lhs : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) * (p : ℤ) ^ r * B i₀ j₀ := by
      rw [hentry]
      exact dvd_neg.mpr hdvd_tail
    have hpeq : (p : ℤ) ^ (r + 2) = (p : ℤ) ^ (r + 1) * (p : ℤ) := pow_succ (p : ℤ) (r + 1)
    have hpeq2 : (p : ℤ) * (p : ℤ) ^ r = (p : ℤ) ^ (r + 1) := by
      rw [pow_succ]; ring
    rw [hpeq, hpeq2] at hdvd_lhs
    have hp_pos : (p : ℤ) ^ (r + 1) ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact hB_not_dvd ((mul_dvd_mul_iff_left hp_pos).mp hdvd_lhs)
  · -- Case q ≠ p: tail is divisible by p^(r + 1)
    have hdvd_tail : (p : ℤ) ^ (r + 1) ∣
        ∑ k ∈ Finset.Icc 2 q,
          ((q.choose k : ℤ) • (((p : ℤ) ^ r) • B) ^ k) i₀ j₀ := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [hterm_pow k]
      simp only [Matrix.smul_apply, smul_eq_mul]
      simp only [Finset.mem_Icc] at hk
      have hle : r + 1 ≤ k * r := by nlinarith
      have hpow_dvd : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (k * r) := pow_dvd_pow (p : ℤ) hle
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow_dvd _) _
    have hdvd_lhs : (p : ℤ) ^ (r + 1) ∣ (q : ℤ) * (p : ℤ) ^ r * B i₀ j₀ := by
      rw [hentry]
      exact dvd_neg.mpr hdvd_tail
    have hpeq : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := pow_succ (p : ℤ) r
    have hcomm : (q : ℤ) * (p : ℤ) ^ r * B i₀ j₀ = (p : ℤ) ^ r * ((q : ℤ) * B i₀ j₀) := by ring
    rw [hpeq, hcomm] at hdvd_lhs
    have hp_pos : (p : ℤ) ^ r ≠ 0 :=
      pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hdvd_qB : (p : ℤ) ∣ (q : ℤ) * B i₀ j₀ := (mul_dvd_mul_iff_left hp_pos).mp hdvd_lhs
    have hcop : IsCoprime (p : ℤ) (q : ℤ) := by
      have hnotdvd : ¬(p ∣ q) := by
        intro h
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
      exact Int.isCoprime_iff_nat_coprime.mpr (hp.coprime_iff_not_dvd.mpr hnotdvd)
    exact hB_not_dvd (hcop.dvd_of_dvd_mul_left hdvd_qB)

private lemma minkowski_general {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℤ) (hord : ∃ m : ℕ, 1 ≤ m ∧ A ^ m = 1)
    (hmod : matMod p n A = 1) : A = 1 := by
  by_contra hne
  classical
  let m := Nat.find hord
  have ⟨hm1, hAm⟩ := Nat.find_spec hord
  have hm_gt : 1 < m := by
    by_contra hle
    have : m = 1 := by omega
    change A ^ m = 1 at hAm
    rw [this, pow_one] at hAm
    exact hne hAm
  let q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  obtain ⟨k, hk⟩ := hq_dvd
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hk_lt : k < m := by
    have := hq_prime.one_lt
    nlinarith
  have hAk_ne : A ^ k ≠ 1 := by
    intro h
    exact Nat.find_min hord hk_lt ⟨hk_pos, h⟩
  have hAk_pow : (A ^ k) ^ q = 1 := by
    rw [← pow_mul, mul_comm k q, ← hk]
    exact hAm
  have hAk_mod : matMod p n (A ^ k) = 1 := by
    rw [matMod_pow, hmod, one_pow]
  exact hAk_ne (minkowski_prime_order hp hp3 hq_prime (A ^ k) hAk_pow hAk_mod)

theorem OMA.solution : type_of% @OMA.S_mo_148998.main := by
  intro p n hp hp3
  refine ⟨fun A hord hmod => minkowski_general hp hp3 A hord hmod, ?_, ?_⟩
  · -- Injectivity of reduction mod p on torsion group homomorphism
    intro G _ ρ htor hinj g h heq
    dsimp only at heq
    have hmul : matMod p n (ρ (g⁻¹ * h) : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      rw [map_mul, Units.val_mul, matMod_mul, ← heq]
      have hinv : matMod p n (ρ g⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
          matMod p n (ρ g : Matrix (Fin n) (Fin n) ℤ) = 1 := by
        rw [← matMod_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        ext i j; simp [matMod, Matrix.one_apply]
      exact hinv
    obtain ⟨m, hm1, hm⟩ := htor (g⁻¹ * h)
    have hpow : (ρ (g⁻¹ * h) : Matrix (Fin n) (Fin n) ℤ) ^ m = 1 := by
      have : ρ ((g⁻¹ * h) ^ m) = 1 := by rw [hm, map_one]
      rw [map_pow] at this
      have := congr_arg Units.val this
      simpa using this
    have hone : (ρ (g⁻¹ * h) : Matrix (Fin n) (Fin n) ℤ) = 1 :=
      minkowski_general hp hp3 _ ⟨m, hm1, hpow⟩ hmul
    have hgh : g⁻¹ * h = 1 := hinj (Units.ext (by simpa using hone))
    exact inv_mul_eq_one.mp hgh
  · -- Triviality when reduction mod p is trivial and ρ is injective
    intro G _ ρ htor hinj hmod g
    obtain ⟨m, hm1, hm⟩ := htor g
    have hpow : (ρ g : Matrix (Fin n) (Fin n) ℤ) ^ m = 1 := by
      have : ρ (g ^ m) = 1 := by rw [hm, map_one]
      rw [map_pow] at this
      have := congr_arg Units.val this
      simpa using this
    have hone : (ρ g : Matrix (Fin n) (Fin n) ℤ) = 1 :=
      minkowski_general hp hp3 _ ⟨m, hm1, hpow⟩ (hmod g)
    exact hinj (Units.ext (by simpa using hone))
