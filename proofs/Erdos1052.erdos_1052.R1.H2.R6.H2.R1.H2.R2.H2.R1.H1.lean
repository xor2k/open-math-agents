import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1
open scoped BigOperators

namespace Erdos1052H1Proof

def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun a => a.Coprime (n / a)

lemma mem_unitaryDivisors {n a : ℕ} (hn : n ≠ 0) :
    a ∈ unitaryDivisors n ↔ ∃ b : ℕ, a * b = n ∧ a.Coprime b := by
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨ha, _⟩, hc⟩
    exact ⟨n / a, Nat.mul_div_cancel' ha, hc⟩
  · rintro ⟨b, hab, hc⟩
    have ha : a ∣ n := ⟨b, hab.symm⟩
    have hapos := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hn)
    refine ⟨⟨ha, hn⟩, ?_⟩
    rw [← hab, Nat.mul_div_cancel_left b hapos]
    exact hc

lemma sum_unitaryDivisors_of_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ a ∈ unitaryDivisors n, a) = 2 * n := by
  have hnpos : 0 < n := hn.2
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
  have hset : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    apply Finset.ext
    intro a
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Nat.mem_divisors, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨ha, _⟩, hc⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hnpos ha) with heq | hlt
      · exact Or.inl heq
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos ha hnpos, hlt⟩, ha, hc⟩
    · rintro (rfl | ⟨_, ha, hc⟩)
      · exact ⟨⟨dvd_rfl, hnpos.ne'⟩, by simp [Nat.div_self hnpos]⟩
      · exact ⟨⟨ha, hnpos.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert hnot, hn.1, two_mul]

lemma sum_unitaryDivisors_prime_pow {r e m : ℕ}
    (hr : r.Prime) (he : 0 < e) (hm : ¬ r ∣ m) :
    (∑ a ∈ unitaryDivisors (r ^ e * m), a) =
      (1 + r ^ e) * (∑ a ∈ unitaryDivisors m, a) := by
  let A : ℕ := r ^ e
  change (∑ a ∈ unitaryDivisors (A * m), a) =
    (1 + A) * (∑ a ∈ unitaryDivisors m, a)
  have hA : 0 < A := pow_pos hr.pos _
  have hrA : r ∣ A := dvd_pow_self r he.ne'
  have hm0 : m ≠ 0 := by
    intro h
    apply hm
    simp [h]
  have hAm : A * m ≠ 0 := mul_ne_zero hA.ne' hm0
  have hcopA : ∀ {a : ℕ}, (¬ r ∣ a) → a.Coprime A := by
    intro a ha
    exact hr.coprime_pow_of_not_dvd ha
  have hfactor : ∀ {a b : ℕ}, a * b = m → ¬ r ∣ a := by
    intro a b hab hra
    exact hm (hra.trans (show a ∣ m from ⟨b, hab.symm⟩))
  have hsplit : ∀ {a b : ℕ}, a * b = A * m → (¬ r ∣ a) →
      ∃ c : ℕ, a * c = m ∧ b = A * c := by
    intro a b hab hra
    have ha : a ∣ m := (hcopA hra).dvd_mul_left.mp ⟨b, hab.symm⟩
    have hapos := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hm0)
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, hc.symm, Nat.mul_left_cancel hapos ?_⟩
    calc
      a * b = A * m := hab
      _ = a * (A * c) := by rw [hc]; ac_rfl
  have hset : unitaryDivisors (A * m) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (fun a => A * a) := by
    apply Finset.ext
    intro a
    rw [mem_unitaryDivisors hAm, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨b, hab, hcop⟩
      by_cases hra : r ∣ a
      · have hrb : ¬ r ∣ b := fun h => hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hra h)
        have hba : b * a = A * m := by simpa only [mul_comm b a] using hab
        obtain ⟨c, hc, ha⟩ := hsplit hba hrb
        rw [ha] at hcop
        refine Or.inr ⟨c, (mem_unitaryDivisors hm0).2 ⟨b, ?_, ?_⟩, ha.symm⟩
        · simpa only [mul_comm c b] using hc
        · exact Nat.Coprime.of_dvd_left (Nat.dvd_mul_left c A) hcop
      · obtain ⟨c, hc, hb⟩ := hsplit hab hra
        rw [hb] at hcop
        exact Or.inl ((mem_unitaryDivisors hm0).2
          ⟨c, hc, Nat.Coprime.of_dvd_right (Nat.dvd_mul_left c A) hcop⟩)
    · rintro (ha | ⟨c, hc, rfl⟩)
      · obtain ⟨b, hab, hcop⟩ := (mem_unitaryDivisors hm0).1 ha
        exact ⟨A * b, by rw [← hab]; ac_rfl, (hcopA (hfactor hab)).mul_right hcop⟩
      · obtain ⟨b, hcb, hcop⟩ := (mem_unitaryDivisors hm0).1 hc
        have hbc : b * c = m := by simpa only [mul_comm b c] using hcb
        exact ⟨b, by rw [mul_assoc, hcb], (hcopA (hfactor hbc)).symm.mul_left hcop⟩
  have hdisj : Disjoint (unitaryDivisors m)
      ((unitaryDivisors m).image (fun a => A * a)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨b, hab, _⟩ := (mem_unitaryDivisors hm0).1 ha
    exact hfactor hab (hrA.trans (Nat.dvd_mul_right A c))
  have hinj : Set.InjOn (fun a : ℕ => A * a) (↑(unitaryDivisors m) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.mul_left_cancel hA hab
  rw [hset, Finset.sum_union hdisj, Finset.sum_image hinj, add_mul, one_mul, Finset.mul_sum]

end Erdos1052H1Proof

open Erdos1052H1Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1.H1 := by
  intro n r q d k t hn hr hq hqne hexp hdvd
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hepos : 0 < n.factorization r :=
    hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
  have hcomponent : 1 + r ^ d ∣ 1 + r ^ n.factorization r := by
    rw [hexp, pow_mul]
    have hk : Odd (2 * k + 1) := ⟨k, rfl⟩
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 1 (r ^ d) hk
  have hfull := hdvd.trans hcomponent
  let m := n / r ^ n.factorization r
  have hm : ¬ r ∣ m := Nat.not_dvd_ordCompl hrprime hn0
  have hproduct : r ^ n.factorization r * m = n :=
    Nat.ordProj_mul_ordCompl_eq_self n r
  have hsum := sum_unitaryDivisors_prime_pow hrprime hepos hm
  rw [hproduct, sum_unitaryDivisors_of_perfect hn] at hsum
  have hdouble : q ^ t ∣ 2 * n := by
    rw [hsum]
    exact Nat.dvd_mul_right_of_dvd hfull _
  have hcop : (q ^ t).Coprime 2 :=
    Nat.Coprime.pow_left t (Odd.coprime_two_right (hq.odd_of_ne_two hqne))
  exact ⟨hcop.dvd_mul_left.mp hdouble, hfull⟩
