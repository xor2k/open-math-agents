import OMAReductions.R_oeis_a348058_R1
import Mathlib

private lemma totient_prime_pow_ge_exp {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    e ≤ (p ^ e).totient := by
  rw [Nat.totient_prime_pow hp he]
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ p - 1 := by omega
  have h2 : e ≤ 2 ^ (e - 1) := by
    induction e with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · simp
      · have hih := ih (by omega)
        have : 2 ^ (n + 1 - 1) = 2 ^ n := rfl
        rw [Nat.add_sub_cancel, pow_succ]
        omega
  have h3 : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp2 (e - 1)
  calc
    e ≤ p ^ (e - 1) := le_trans h2 h3
    _ = p ^ (e - 1) * 1 := (mul_one _).symm
    _ ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul_left _ h1

private lemma sum_range_mul_zmod {d m t : ℕ} (hd : 0 < d) :
    ∑ j ∈ Finset.range (d * m), (j : ZMod d) ^ t =
      (m : ZMod d) * ∑ r ∈ Finset.range d, (r : ZMod d) ^ t := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hshift :
        ∑ r ∈ Finset.range d, ((d * m + r : ℕ) : ZMod d) ^ t =
          ∑ r ∈ Finset.range d, (r : ZMod d) ^ t := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hshift]
    push_cast
    ring

private lemma sum_Icc_eq_sum_range_zmod {k d t : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hdk : d ∣ k)
    (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 k, (j : ZMod d) ^ t = ∑ j ∈ Finset.range k, (j : ZMod d) ^ t := by
  have : NeZero d := ⟨by omega⟩
  have h0 : ((0 : ℕ) : ZMod d) ^ t = 0 := by rw [Nat.cast_zero, zero_pow (by omega)]
  have hk0 : (k : ZMod d) ^ t = 0 := by
    rw [(ZMod.natCast_eq_zero_iff k d).mpr hdk, zero_pow (by omega)]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hk_not_mem : k ∉ Finset.Ico 1 k := by simp
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : 0 ∉ Finset.Ico 1 k := by simp
  rw [hIcc, Finset.sum_insert hk_not_mem, hrange, Finset.sum_insert h0_not_mem, hk0, h0]

private lemma prime_pow_dvd_solution {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ k.primeFactors) :
    p ^ (k.factorization p) ∣
      OMA.S_oeis_a348058.A235137 k + ∑ q ∈ k.primeFactors, k / q := by
  set e := k.factorization p
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk_ne : k ≠ 0 := by omega
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp_prime hk_ne (Nat.dvd_of_mem_primeFactors hp)
  have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_prime.pos
  have : NeZero (p ^ e) := ⟨by omega⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [OMA.S_oeis_a348058.A235137]
  -- Part 1: sum of j ^ k.totient
  have htot_pos : 1 ≤ k.totient := Nat.totient_pos.mpr hk
  have hIcc := sum_Icc_eq_sum_range_zmod hk hpe_pos hpe_dvd htot_pos (t := k.totient)
  set m := k / p ^ e
  have hkm : k = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hsum_mul :
      ∑ j ∈ Finset.range k, (j : ZMod (p ^ e)) ^ k.totient =
        (m : ZMod (p ^ e)) * ∑ r ∈ Finset.range (p ^ e), (r : ZMod (p ^ e)) ^ k.totient := by
    rw [show Finset.range k = Finset.range (p ^ e * m) by rw [hkm]]
    exact sum_range_mul_zmod hpe_pos
  have hrange_sum :
      ∑ r ∈ Finset.range (p ^ e), (r : ZMod (p ^ e)) ^ k.totient = ((p ^ e).totient : ZMod (p ^ e)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p ^ e)) (fun r => p.Coprime r)]
    have hcop :
        ∑ r ∈ (Finset.range (p ^ e)).filter (fun r => p.Coprime r),
            (r : ZMod (p ^ e)) ^ k.totient =
          ∑ _r ∈ (Finset.range (p ^ e)).filter (fun r => p.Coprime r), (1 : ZMod (p ^ e)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hrcop : Nat.Coprime r (p ^ e) := hr.2.symm.pow_right e
      have hmod1 : r ^ (p ^ e).totient ≡ 1 [MOD p ^ e] := Nat.ModEq.pow_totient hrcop
      have hdvd_tot : (p ^ e).totient ∣ k.totient := Nat.totient_dvd_of_dvd hpe_dvd
      rcases hdvd_tot with ⟨c, hc⟩
      have hmod2 : r ^ k.totient ≡ 1 [MOD p ^ e] := by
        rw [hc, pow_mul]
        simpa using hmod1.pow c
      simpa using (ZMod.natCast_eq_natCast_iff (r ^ k.totient) 1 (p ^ e)).mpr hmod2
    have hnotcop :
        ∑ r ∈ (Finset.range (p ^ e)).filter (fun r => ¬ p.Coprime r),
            (r : ZMod (p ^ e)) ^ k.totient = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hpr : p ∣ r := hp_prime.coprime_iff_not_dvd.not_left.mp hr.2
      have hpe_r : p ^ e ∣ r ^ e := pow_dvd_pow_of_dvd hpr e
      have he_tot : e ≤ k.totient :=
        le_trans (totient_prime_pow_ge_exp hp_prime he)
          (Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd hpe_dvd))
      have hre_tot : r ^ e ∣ r ^ k.totient := pow_dvd_pow r he_tot
      have hdvd_tot : p ^ e ∣ r ^ k.totient := dvd_trans hpe_r hre_tot
      exact_mod_cast (ZMod.natCast_eq_zero_iff (r ^ k.totient) (p ^ e)).mpr hdvd_tot
    rw [hcop, hnotcop, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    exact (Nat.coprime_pow_left_iff (by omega : 0 < e) p r).symm
  -- Part 2: sum of k / q
  have hdiv_sum :
      ∑ q ∈ k.primeFactors, ((k / q : ℕ) : ZMod (p ^ e)) = ((k / p : ℕ) : ZMod (p ^ e)) := by
    rw [← Finset.add_sum_erase _ _ hp]
    have hother : ∑ q ∈ k.primeFactors.erase p, ((k / q : ℕ) : ZMod (p ^ e)) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_erase] at hq
      have hqp : q ≠ p := hq.1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.2
      have hq_dvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq.2
      have hcop_qp : Nat.Coprime q (p ^ e) :=
        (hq_prime.coprime_iff_not_dvd.mpr fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp h)).pow_right e
      have hmul_dvd : q * p ^ e ∣ k := hcop_qp.mul_dvd_of_dvd_of_dvd hq_dvd hpe_dvd
      have hpe_kq : p ^ e ∣ k / q := (Nat.dvd_div_iff_mul_dvd hq_dvd).mpr (mul_comm (p ^ e) q ▸ hmul_dvd)
      exact (ZMod.natCast_eq_zero_iff (k / q) (p ^ e)).mpr hpe_kq
    rw [hother, add_zero]
  -- Combine
  rw [hIcc, hsum_mul, hrange_sum, hdiv_sum]
  have hkp : k / p = m * p ^ (e - 1) := by
    have hpe_eq : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    have hkm' : k = (m * p ^ (e - 1)) * p := by
      rw [hkm, hpe_eq]
      ring
    rw [hkm', Nat.mul_div_cancel _ hp_prime.pos]
  have htot_add : (p ^ e).totient + p ^ (e - 1) = p ^ e := by
    rw [Nat.totient_prime_pow hp_prime he]
    have h1 : 1 ≤ p := hp_prime.pos
    calc
      p ^ (e - 1) * (p - 1) + p ^ (e - 1)
          = p ^ (e - 1) * (p - 1 + 1) := by ring
      _ = p ^ (e - 1) * p := by rw [Nat.sub_add_cancel h1]
      _ = p ^ (e - 1 + 1) := (pow_succ p (e - 1)).symm
      _ = p ^ e := by rw [Nat.sub_add_cancel he]
  have hsum_nat : m * (p ^ e).totient + k / p = k := by
    rw [hkp]
    calc
      m * (p ^ e).totient + m * p ^ (e - 1)
          = m * ((p ^ e).totient + p ^ (e - 1)) := by ring
      _ = m * p ^ e := by rw [htot_add]
      _ = p ^ e * m := mul_comm _ _
      _ = k := hkm.symm
  norm_cast
  rw [hsum_nat]
  exact (ZMod.natCast_eq_zero_iff k (p ^ e)).mpr hpe_dvd

theorem OMA.solution : OMA.R_oeis_a348058_R1.H1 := by
  intro k hk
  rw [Nat.modEq_zero_iff_dvd]
  have hk_ne : k ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk_ne]
  set X := OMA.S_oeis_a348058.A235137 k + ∑ q ∈ k.primeFactors, k / q
  have hsub : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ k.primeFactors) →
      ∏ p ∈ s, p ^ k.factorization p ∣ X := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp_not_mem ih =>
      rw [Finset.prod_insert hp_not_mem]
      have hp_mem : p ∈ k.primeFactors := hs p (Finset.mem_insert_self p s)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hdvd_p : p ^ k.factorization p ∣ X := prime_pow_dvd_solution hk hp_mem
      have hdvd_s : ∏ q ∈ s, q ^ k.factorization q ∣ X :=
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ k.factorization p) (∏ q ∈ s, q ^ k.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_mem : q ∈ k.primeFactors := hs q (Finset.mem_insert_of_mem hq)
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hpq : p ≠ q := fun h => hp_not_mem (h ▸ hq)
        exact ((hp_prime.coprime_iff_not_dvd.mpr fun h =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp h)).pow_left _).pow_right _
      exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_s
  exact hsub k.primeFactors fun _ h => h
