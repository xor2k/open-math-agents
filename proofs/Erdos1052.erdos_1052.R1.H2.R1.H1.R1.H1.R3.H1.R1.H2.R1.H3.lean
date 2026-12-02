import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib

/-! For a unitary perfect number n, the sum of all unitary divisors is 2n. The unitary
divisors of n correspond to subsets S of the prime divisors (d = ∏_{p ∈ S} p^{v_p(n)}), so this
sum equals ∏ (1 + p^{v_p(n)}). Dividing by n = ∏ p^{v_p(n)} gives ∏ (1 + p^{-v_p(n)}) = 2.
Splitting off the prime 2 (n is even with exponent a ≥ 1) gives the stated identity. -/

namespace UPH3

open Finset

abbrev U (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))

lemma mem_U {n d : ℕ} : d ∈ U n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

/-- partial product -/
def f (n : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

lemma f_ne {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) : f n S ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma f_fact {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (f n S).factorization q = if q ∈ S then n.factorization q else 0 := by
  unfold f
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact sum_ite_eq' S q _

lemma f_mem {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) : f n S ∈ U n := by
  have h0 := f_ne hS
  have hdvd : f n S ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [f_fact hS]
    split_ifs <;> simp
  refine mem_U.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / f n S ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [f_fact hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, f_fact hS] at e2
  split_ifs at e1 e2 <;> omega

lemma U_fact {n d : ℕ} (h : d ∈ U n) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_U.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma U_eq_f {n d : ℕ} (h : d ∈ U n) : f n d.primeFactors = d := by
  obtain ⟨hd, hn, -⟩ := mem_U.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq (f_ne hsub) hd0 fun q => by
    rw [f_fact hsub, U_fact h]

lemma sum_U {n : ℕ} (hn : n ≠ 0) : ∑ d ∈ U n, d = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij (fun S => f n S) (fun S hS => f_mem hn (Finset.mem_powerset.mp hS))
    ?_ ?_ (fun S _ => rfl)
  · intro S hS T hT hST
    have hS' := Finset.mem_powerset.mp hS
    have hT' := Finset.mem_powerset.mp hT
    have key : ∀ S T : Finset ℕ, S ⊆ n.primeFactors → T ⊆ n.primeFactors → f n S = f n T → S ⊆ T := by
      intro S T hS hT h q hq
      have := congrArg (fun x => x.factorization q) h
      rw [f_fact hS, f_fact hT, if_pos hq] at this
      by_contra hqT
      rw [if_neg hqT] at this
      have hpos := (Nat.prime_of_mem_primeFactors (hS hq)).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors (hS hq))
      omega
    have hST' : f n S = f n T := hST
    exact Finset.Subset.antisymm (key S T hS' hT' hST') (key T S hT' hS' hST'.symm)
  · intro d hd
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_U.mp hd).1 hn),
      U_eq_f hd⟩

lemma prod_self {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := U_eq_f (n := n) (d := n) (by
    rw [mem_U, Nat.div_self (Nat.pos_of_ne_zero hn)]
    exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩)
  exact h

lemma sum_U_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  rw [← sum_U hpos.ne']
  have hmem : n ∈ U n := by
    rw [mem_U, Nat.div_self hpos]
    exact ⟨dvd_rfl, hpos.ne', Nat.coprime_one_right n⟩
  have hpr : Erdos1052.properUnitaryDivisors n = (U n).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, hc⟩
      exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
    · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0,
        lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩
  rw [hpr] at hs
  have := Finset.sum_erase_add (U n) (fun d => d) hmem
  beta_reduce at this
  omega

lemma rat_all {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have hid := sum_U_perfect h
  have hpow := prod_self hn
  have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have e1 : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [add_div, div_self (hne p hp), add_comm]
  rw [e1, Finset.prod_div_distrib]
  have c1 : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hid
  have c2 : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
    exact_mod_cast hpow
  rw [c1, c2]
  have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_assoc, div_self this, mul_one]

lemma even_n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hodd
  have hn : n ≠ 0 := h.2.ne'
  have hid := sum_U_perfect h
  have hodd' : Odd n := Nat.odd_iff.mpr (by omega)
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have h2 : ∀ p ∈ n.primeFactors, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := by
      refine hpp.odd_of_ne_two ?_
      rintro rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    rcases (hpo.pow (n := n.factorization p)) with ⟨k, hk⟩
    exact Nat.prime_two.factorization_pos_of_dvd (hne p hp) ⟨k + 1, by omega⟩
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcard : n.primeFactors.card ≤ (2 * n).factorization 2 := by
    rw [← hid, key, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h2
  have hv : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  rw [hv] at hcard
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hid
    simp at hid
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    rw [hp] at hid
    have hpow := prod_self hn
    rw [hp] at hpow
    simp only [Finset.prod_singleton] at hid hpow
    have : n = 1 := by omega
    subst this
    simp at hp

lemma main_id {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hn : n ≠ 0 := h.2.ne'
  have hev : 2 ∣ n := even_n h
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hev, hn⟩
  have hv : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
  rw [hv]
  have := Finset.mul_prod_erase n.primeFactors
    (fun p => (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) h2
  rw [rat_all h] at this
  have hx : ((2 : ℚ) ^ n.factorization 2) ≠ 0 := by positivity
  have hy : ((2 : ℚ) ^ n.factorization 2 + 1) ≠ 0 := by positivity
  rw [eq_div_iff hy]
  simp only [Nat.cast_ofNat] at this
  field_simp at this ⊢
  linarith

end UPH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H3
  intro n hn _ _ _ _
  exact UPH3.main_id hn
