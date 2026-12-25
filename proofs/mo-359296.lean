import OMAStatements.S_mo_359296

/-!
Source: https://mathoverflow.net/questions/359296
Credit: @Kay0k1

Milnor-Novikov binomial gcd criterion underlying the polynomial generators of
the unitary bordism ring pi_*(MU) (in particular the exceptional degrees
n = p^t - 1 for primes p, including odd primes): for every integer m >= 2,
the greatest common divisor of the interior binomial coefficients C(m, k)
(1 <= k <= m - 1) equals p when m = p^t is a prime power (p prime, t >= 1),
and equals 1 otherwise. This governs the divisibility of the Milnor
characteristic number s_n on unitary bordism classes.
-/

open OMA.S_mo_359296

private lemma coeff_one_add_X_pow (p m k : ℕ) [Fact p.Prime] :
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ m).coeff k = (Nat.choose m k : ZMod p) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

private lemma choose_pred_pow_not_dvd (p t : ℕ) (hp : p.Prime) (ht : 1 ≤ t) :
    ¬ p ∣ Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ k : ℕ, k ≤ p ^ t - 1 →
      (Nat.choose (p ^ t - 1) k : ZMod p) = (-1 : ZMod p) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < p ^ t := pow_pos hp.pos t
      have hlt : k + 1 < p ^ t := by omega
      have hsum : (Nat.choose (p ^ t) (k + 1) : ZMod p) = 0 := by
        have hdvd := hp.dvd_choose_pow (n := t) (k := k + 1) (by omega) hlt.ne
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hpas : Nat.choose (p ^ t) (k + 1) =
          Nat.choose (p ^ t - 1) k + Nat.choose (p ^ t - 1) (k + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p ^ t by omega)]
        rw [Nat.choose_succ_succ]
      rw [hpas, Nat.cast_add, ih (by omega)] at hsum
      have heq : (Nat.choose (p ^ t - 1) (k + 1) : ZMod p) = -(-1 : ZMod p) ^ k :=
        eq_neg_of_add_eq_zero_right hsum
      rw [heq, pow_succ]
      ring
  have hle : p ^ (t - 1) - 1 ≤ p ^ t - 1 := by
    have : p ^ (t - 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  intro hdvd
  have h0 : (Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [h1 _ hle] at h0
  exact pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) h0

theorem OMA.solution : type_of% @OMA.S_mo_359296.main := by
  intro m hm g
  constructor
  · intro p t hp ht hmt
    subst hmt
    have hpdvd : p ∣ g := by
      apply Finset.dvd_gcd
      intro k hk
      rw [Finset.mem_Ioo] at hk
      exact hp.dvd_choose_pow (by omega) hk.2.ne
    have h1mem : 1 ∈ Finset.Ioo 0 (p ^ t) := by
      rw [Finset.mem_Ioo]
      exact ⟨by omega, hm⟩
    have hg_dvd_pt : g ∣ p ^ t := by
      simpa [Nat.choose_one_right] using
        (Finset.gcd_dvd (f := fun k => Nat.choose (p ^ t) k) h1mem)
    have hk_mem : p ^ (t - 1) ∈ Finset.Ioo 0 (p ^ t) := by
      rw [Finset.mem_Ioo]
      constructor
      · exact pow_pos hp.pos _
      · exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hg_dvd_c : g ∣ Nat.choose (p ^ t) (p ^ (t - 1)) := Finset.gcd_dvd hk_mem
    have hmul : p ^ (t - 1) * Nat.choose (p ^ t) (p ^ (t - 1)) =
        p ^ t * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) := by
      have h := Nat.add_one_mul_choose_eq (p ^ t - 1) (p ^ (t - 1) - 1)
      have hpt : p ^ t - 1 + 1 = p ^ t := Nat.sub_add_cancel (by omega)
      have hpt1 : p ^ (t - 1) - 1 + 1 = p ^ (t - 1) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
      rw [hpt, hpt1] at h
      linarith
    have hceq : Nat.choose (p ^ t) (p ^ (t - 1)) =
        p * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) := by
      have hpt_split : p ^ t = p ^ (t - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
      have hmul' : p ^ (t - 1) * Nat.choose (p ^ t) (p ^ (t - 1)) =
          p ^ (t - 1) * (p * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1)) := by
        calc p ^ (t - 1) * Nat.choose (p ^ t) (p ^ (t - 1))
            = p ^ t * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) := hmul
          _ = (p ^ (t - 1) * p) * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1) := by rw [hpt_split]
          _ = p ^ (t - 1) * (p * Nat.choose (p ^ t - 1) (p ^ (t - 1) - 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (t - 1)) hmul'
    rw [hceq] at hg_dvd_c
    have hnotdvd : ¬ p ^ 2 ∣ g := by
      intro hp2
      have h2 := dvd_trans hp2 hg_dvd_c
      rw [sq] at h2
      have := (Nat.mul_dvd_mul_iff_left hp.pos).mp h2
      exact choose_pred_pow_not_dvd p t hp ht this
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pt with ⟨k, hk_le, hgk⟩
    rw [hgk] at hpdvd hnotdvd ⊢
    have hk_ge : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      subst hk0
      exact hp.not_dvd_one hpdvd
    have hk_lt : k < 2 := by
      by_contra hge
      have h2le : 2 ≤ k := by omega
      exact hnotdvd (Nat.pow_dvd_pow p h2le)
    have : k = 1 := by omega
    subst this
    simp
  · intro hnp
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have h1mem : 1 ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]; omega
    have hp_m : p ∣ m := dvd_trans hpdvd
      (by simpa [Nat.choose_one_right] using
        (Finset.gcd_dvd (f := fun k => Nat.choose m k) h1mem))
    let a := padicValNat p m
    have ha_pos : 1 ≤ a := by
      exact one_le_padicValNat_of_dvd (by omega) hp_m
    have hpa_dvd : p ^ a ∣ m := pow_padicValNat_dvd
    obtain ⟨b, hb⟩ := hpa_dvd
    have hp_ndvd_b : ¬ p ∣ b := by
      intro hpb
      have : p ^ (a + 1) ∣ m := by
        rw [hb, pow_succ]
        exact mul_dvd_mul_left (p ^ a) hpb
      have hle := padicValNat_dvd_iff_le (p := p) (n := a + 1) (a := m) (by omega) |>.mp this
      omega
    have hb_gt_1 : 1 < b := by
      by_contra hle
      interval_cases b
      · omega
      · apply hnp
        rw [hb, mul_one]
        exact hp.isPrimePow.pow (by omega)
    have hk_mem : p ^ a ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]
      constructor
      · exact pow_pos hp.pos a
      · rw [hb]
        nlinarith [pow_pos hp.pos a]
    have hp_choose : p ∣ Nat.choose m (p ^ a) := dvd_trans hpdvd (Finset.gcd_dvd hk_mem)
    have hzero : (Nat.choose m (p ^ a) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_choose
    have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ m).coeff (p ^ a) = (b : ZMod p) := by
      rw [hb, pow_mul, add_pow_char_pow, one_pow, add_comm, add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, ← Polynomial.C_eq_natCast,
        Polynomial.coeff_mul_C]
      rw [Finset.sum_eq_single 1]
      · simp [pow_one, Polynomial.coeff_X_pow, Nat.choose_one_right]
      · intro i hi hne1
        rw [Finset.mem_range] at hi
        by_cases h0 : i = 0
        · subst h0
          simp only [pow_zero, Polynomial.coeff_one, Nat.choose_zero_right,
            if_neg (pow_ne_zero a hp.ne_zero), zero_mul]
        · have hne_mul : p ^ a * i ≠ p ^ a := by
            intro heq
            have : i = 1 := by
              nlinarith [pow_pos hp.pos a]
            exact hne1 this
          rw [← pow_mul, Polynomial.coeff_X_pow]
          simp [hne_mul.symm]
      · intro h1
        exfalso
        exact h1 (Finset.mem_range.mpr (by omega))
    rw [coeff_one_add_X_pow] at hpoly
    rw [hpoly] at hzero
    exact hp_ndvd_b ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
