import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2

/-- Sum of the unitary divisors of `n`. -/
def US (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

lemma US_split (q e k : ℕ) (hq : q.Prime) (he : 0 < e) (hk : ¬ q ∣ k) (hk0 : 0 < k) :
    US (q ^ e * k) = (1 + q ^ e) * US k := by
  classical
  have hm : 0 < q ^ e := pow_pos hq.pos e
  have hcop : (q ^ e).Coprime k :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 hk)
  have hset : (q ^ e * k).divisors.filter (fun d => d.Coprime (q ^ e * k / d)) =
      k.divisors.filter (fun d => d.Coprime (k / d)) ∪
      (k.divisors.filter (fun d => d.Coprime (k / d))).image (fun d => q ^ e * d) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, hcd⟩
      by_cases hqd : q ∣ d
      · right
        have h1 : ¬ q ∣ q ^ e * k / d := by
          intro h
          have := Nat.dvd_gcd hqd h
          rw [hcd] at this
          exact hq.one_lt.ne' (Nat.dvd_one.1 this)
        have h2 : (q ^ e).Coprime (q ^ e * k / d) :=
          Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).2 h1)
        have h3 : q ^ e ∣ d * (q ^ e * k / d) := by
          rw [Nat.mul_div_cancel' hd]; exact dvd_mul_right _ _
        obtain ⟨d', rfl⟩ := h2.dvd_of_dvd_mul_right h3
        have hd' : d' ∣ k := Nat.dvd_of_mul_dvd_mul_left hm hd
        have hdiv : q ^ e * k / (q ^ e * d') = k / d' := Nat.mul_div_mul_left _ _ hm
        rw [hdiv] at hcd
        exact ⟨d', ⟨⟨hd', hk0.ne'⟩, hcd.coprime_mul_left⟩, rfl⟩
      · left
        have h2 : d.Coprime (q ^ e) :=
          (Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hq).2 hqd).symm)
        have hdk : d ∣ k := h2.dvd_of_dvd_mul_left hd
        refine ⟨⟨hdk, hk0.ne'⟩, ?_⟩
        have : q ^ e * k / d = q ^ e * (k / d) := Nat.mul_div_assoc _ hdk
        rw [this] at hcd
        exact hcd.coprime_mul_left_right
    · rintro (⟨⟨hd, -⟩, hcd⟩ | ⟨d', ⟨⟨hd', -⟩, hcd⟩, rfl⟩)
      · refine ⟨⟨Dvd.dvd.mul_left hd _, by positivity⟩, ?_⟩
        have : q ^ e * k / d = q ^ e * (k / d) := Nat.mul_div_assoc _ hd
        rw [this]
        have h2 : d.Coprime (q ^ e) := (hcop.symm.coprime_dvd_left hd).symm.symm
        exact Nat.Coprime.mul_right h2 hcd
      · refine ⟨⟨mul_dvd_mul_left _ hd', by positivity⟩, ?_⟩
        rw [Nat.mul_div_mul_left _ _ hm]
        refine Nat.Coprime.mul_left ?_ hcd
        exact (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd'))
  have hdisj : Disjoint (k.divisors.filter (fun d => d.Coprime (k / d)))
      ((k.divisors.filter (fun d => d.Coprime (k / d))).image (fun d => q ^ e * d)) := by
    rw [Finset.disjoint_left]
    intro d hd hd2
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image] at hd hd2
    obtain ⟨d', -, rfl⟩ := hd2
    apply hk
    exact (dvd_pow_self q he.ne').trans ((dvd_mul_right _ _).trans hd.1.1)
  unfold US
  rw [hset, Finset.sum_union hdisj, Finset.sum_image]
  · rw [← Finset.mul_sum]; ring
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hm h

lemma US_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) : US n = 2 * n := by
  obtain ⟨h1, h2⟩ := hn
  unfold Erdos1052.properUnitaryDivisors at h1
  unfold US
  have : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n ((Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d))) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd h2 hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd h2, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨-, -⟩, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, h2.ne'⟩, by rw [Nat.div_self h2]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, h2.ne'⟩, hc⟩
  rw [this, Finset.sum_insert (by simp), h1]; ring

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.H1 := by
  intro n q hn hq h5 hev
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have he : 0 < n.factorization q :=
    hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
  set e := n.factorization q with hedef
  have hdecomp : q ^ e * (n / q ^ e) = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hnd : ¬ q ∣ n / q ^ e := Nat.not_dvd_ordCompl hqp hn0
  have hk0 : 0 < n / q ^ e := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at hdecomp; exact hn0 hdecomp.symm)
  have hsplit := OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.US_split q e _ hqp he hnd hk0
  rw [hdecomp, OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.US_eq n hn] at hsplit
  have h5d : 5 ∣ 1 + q ^ e := by
    obtain ⟨t, ht⟩ := hev
    have : q ^ e = (q ^ (e / 2)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [this]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two, Nat.mul_mod]
    rcases h5 with h | h <;> simp [h]
  have h2n : 5 ∣ 2 * n := h5d.trans ⟨_, hsplit⟩
  have h5n : 5 ∣ n := (by norm_num : Nat.Coprime 5 2).dvd_of_dvd_mul_left h2n
  refine ⟨Finset.mem_erase.2 ⟨by norm_num, Nat.mem_primeFactors.2 ⟨by norm_num, h5n, hn0⟩⟩, h5d⟩
