import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1
open scoped BigOperators

namespace Erdos1052Partner

def primePart (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ n.factorization p

lemma mem_primeFactors_iff {n p : ℕ} :
    p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

lemma primePart_self {n : ℕ} (hn : n ≠ 0) : primePart n n.primeFactors = n := by
  have h : n.factorization.prod (fun p k => p ^ k) = n := by
    first
    | exact Nat.prod_factorization_pow_eq_self hn
    | exact Nat.factorization_prod_pow_eq_self hn
  simpa only [primePart, Nat.prod_factorization_eq_prod_primeFactors] using h

lemma primePart_ne_zero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    primePart n s ≠ 0 := by
  unfold primePart
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

lemma primePart_primeFactors {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (primePart n s).primeFactors = s := by
  revert hs
  induction s using Finset.induction_on with
  | empty => simp [primePart]
  | @insert p t hp ih =>
    intro hsub
    have hp_mem : p ∈ n.primeFactors := hsub (Finset.mem_insert_self p t)
    have ht : t ⊆ n.primeFactors := by
      intro r hr
      exact hsub (Finset.mem_insert_of_mem hr)
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_exp := mem_primeFactors_iff.mp hp_mem
    have hp_pow : p ^ n.factorization p ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have hprod : primePart n (insert p t) =
        p ^ n.factorization p * primePart n t := by
      unfold primePart
      exact Finset.prod_insert hp
    apply Finset.ext
    intro r
    simp only [hprod, Nat.primeFactors_mul hp_pow (primePart_ne_zero ht),
      Nat.primeFactors_prime_pow hp_exp hp_prime, ih ht, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_insert]

lemma primePart_unitary {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) :
    primePart n s ∣ n ∧ (primePart n s).Coprime (n / primePart n s) := by
  let t := n.primeFactors \ s
  have ht : t ⊆ n.primeFactors := by
    intro p hp
    exact (Finset.mem_sdiff.mp hp).1
  have hmul : primePart n t * primePart n s = n := by
    exact (Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hs).trans
      (primePart_self hn)
  have hs0 := primePart_ne_zero hs
  have hquot : n / primePart n s = primePart n t := by
    calc
      n / primePart n s = (primePart n t * primePart n s) / primePart n s :=
        congrArg (fun m : ℕ => m / primePart n s) hmul.symm
      _ = primePart n t := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0)
  refine ⟨⟨primePart n t, hmul.symm.trans (Nat.mul_comm _ _)⟩, ?_⟩
  rw [hquot]
  apply (Nat.disjoint_primeFactors hs0 (primePart_ne_zero ht)).mp
  rw [primePart_primeFactors hs, primePart_primeFactors ht]
  apply Finset.disjoint_left.mpr
  intro p hp hpt
  exact (Finset.mem_sdiff.mp hpt).2 hp

lemma primePart_of_unitary {n d : ℕ} (hd0 : d ≠ 0) (hd : d ∣ n)
    (hc : d.Coprime (n / d)) : primePart n d.primeFactors = d := by
  calc
    primePart n d.primeFactors = primePart d d.primeFactors := by
      unfold primePart
      apply Finset.prod_congr rfl
      intro p hp
      have hf := Nat.factorization_eq_of_coprime_left hc
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
      rw [Nat.mul_div_cancel' hd] at hf
      rw [hf]
    _ = d := primePart_self hd0

lemma mem_proper {n d : ℕ} :
    d ∈ Erdos1052.properUnitaryDivisors n ↔
      (1 ≤ d ∧ d < n) ∧ d ∣ n ∧ d.Coprime (n / d) := by
  rw [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]

lemma unitary_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n := by
  have hn_pos : 0 < n := hn.2
  have hn0 := ne_of_gt hn_pos
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro hm
    exact (lt_irrefl n) (mem_proper.mp hm).1.2
  rw [Finset.prod_add_one]
  change (∑ s ∈ n.primeFactors.powerset, primePart n s) = 2 * n
  calc
    _ = ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d := by
      refine Finset.sum_bij (fun s _ => primePart n s) ?_ ?_ ?_ ?_
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        obtain ⟨hdvd, hc⟩ := primePart_unitary hn0 hsub
        apply Finset.mem_insert.mpr
        by_cases heq : primePart n s = n
        · exact Or.inl heq
        · have hpos := Nat.pos_of_ne_zero (primePart_ne_zero hsub)
          have hlt := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd) heq
          exact Or.inr (mem_proper.mpr ⟨⟨hpos, hlt⟩, hdvd, hc⟩)
      · intro s hs t ht heq
        calc
          s = (primePart n s).primeFactors :=
            (primePart_primeFactors (Finset.mem_powerset.mp hs)).symm
          _ = (primePart n t).primeFactors := congrArg Nat.primeFactors heq
          _ = t := primePart_primeFactors (Finset.mem_powerset.mp ht)
      · intro d hd
        rcases Finset.mem_insert.mp hd with heq | hd
        · exact ⟨n.primeFactors, Finset.mem_powerset_self _,
            (primePart_self hn0).trans heq.symm⟩
        · obtain ⟨⟨hpos, _⟩, hdvd, hc⟩ := mem_proper.mp hd
          exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0),
            primePart_of_unitary (by omega) hdvd hc⟩
      · intro s hs
        rfl
    _ = 2 * n := by rw [Finset.sum_insert hn_not_mem, hn.1, two_mul]

end Erdos1052Partner

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1 := by
  intro n hn q hq hrepeat hsimple
  have hn_pos : 0 < n := hn.2
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hq_pos := hprime.pos
  have htwoq_pos : 0 < 2 * q := by omega
  have hpartner : 2 * q - 1 ∈ n.primeFactors := by
    apply Erdos1052Partner.mem_primeFactors_iff.mpr
    rw [hsimple]
    exact one_ne_zero
  let f : ℕ → ℕ := fun r => r ^ n.factorization r + 1
  let s := n.primeFactors.erase (2 * q - 1)
  have heval : f (2 * q - 1) = 2 * q := by
    change (2 * q - 1) ^ n.factorization (2 * q - 1) + 1 = 2 * q
    rw [hsimple, pow_one]
    omega
  have hsplit : (2 * q) * s.prod f = 2 * n := by
    have herase := Finset.mul_prod_erase n.primeFactors f hpartner
    rw [heval] at herase
    exact herase.trans (Erdos1052Partner.unitary_product hn)
  have hq_sq : q ^ 2 ∣ n :=
    (hprime.pow_dvd_iff_le_factorization (ne_of_gt hn_pos)).mpr hrepeat
  have hrest : q ∣ s.prod f := by
    obtain ⟨k, hk⟩ := hq_sq
    refine ⟨k, Nat.eq_of_mul_eq_mul_left htwoq_pos ?_⟩
    calc
      (2 * q) * s.prod f = 2 * n := hsplit
      _ = (2 * q) * (q * k) := by rw [hk] <;> ring
  obtain ⟨r, hr, hdiv⟩ := hprime.prime.exists_mem_finset_dvd hrest
  have hr_erase : r ∈ n.primeFactors.erase (2 * q - 1) := hr
  obtain ⟨hr_ne, hr_mem⟩ := Finset.mem_erase.mp hr_erase
  exact ⟨r, hr_mem, hr_ne, hdiv⟩
