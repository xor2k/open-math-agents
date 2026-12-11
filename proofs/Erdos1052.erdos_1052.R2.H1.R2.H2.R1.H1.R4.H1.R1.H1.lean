import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H1 := by
  intro n hn p hp hp2
  obtain ⟨hn_pos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne', hsum]
  let S := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  have hS_dvd : ∀ q ∈ S, p ∣ 1 + q ^ n.factorization q := by
    intro q hq
    obtain ⟨hqm, hne, hd⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hndvd : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h).symm
    have : Fact p.Prime := ⟨hp⟩
    have hq_zmod : (q : ZMod p) ≠ 0 := by
      intro hz
      exact hndvd ((ZMod.natCast_eq_zero_iff q p).mp hz)
    have hflt : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_zmod
    have hpow : (q : ZMod p) ^ n.factorization q = (q : ZMod p) ^ (n.factorization q % (p - 1)) := by
      conv_lhs => rw [← Nat.div_add_mod (n.factorization q) (p - 1)]
      rw [pow_add, pow_mul, hflt, one_pow, one_mul]
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    rw [hpow]
    exact hd
  have hp_pow_dvd : p ^ S.card ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := by
    calc
      p ^ S.card = ∏ _q ∈ S, p := by simp
      _ ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := Finset.prod_dvd_prod_of_dvd _ _ hS_dvd
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod_dvd : ∏ q ∈ S, (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors (fun q => 1 + q ^ n.factorization q) hS_sub
  have hdvd_2n : p ^ S.card ∣ 2 * n := hp_pow_dvd.trans hprod_dvd
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hle : S.card ≤ (2 * n).factorization p := (hp.pow_dvd_iff_le_factorization h2n_ne).mp hdvd_2n
  have h2_ndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by norm_num) hn_pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2_ndvd, zero_add] at hle
  exact hle
