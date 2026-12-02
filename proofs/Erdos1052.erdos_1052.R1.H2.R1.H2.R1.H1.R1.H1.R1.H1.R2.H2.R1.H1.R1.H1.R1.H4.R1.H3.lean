import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
The abundancy budget for a unitary perfect number after removing seven simple prime factors.

The unitary-divisor product formula is from Erdos1052.erdos_1052.R9.H2.R2.H3.
-/

open scoped BigOperators
private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma prod_eq_two_mul_and_self {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hself_mem : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, hn⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ hself_mem, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hfac_pp : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]),
      Finset.sum_ite_eq']
  have hpf_pp : ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS; ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_pp S hS]
    split_ifs with hq
    · simp only [hq, iff_true]; exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
    · simp [hq]
  have hmem_pp : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    intro S hS
    have h0 := hpp0 S hS
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [hfac_pp S hS]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [hfac_pp S hS] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac_pp S hS] at e2
    split_ifs at e1 e2 <;> omega
  have heq_pp : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hd
    obtain ⟨hdn, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
    have hsub := Nat.primeFactors_mono hdn hn
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hfac_pp _ hsub]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqd h')
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  refine ⟨?_, (heq_pp n hself_mem).symm⟩
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => hmem_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => (heq_pp d hd).symm)
    (fun S hS => hpf_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => heq_pp d hd)).symm

private lemma abundancy_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  obtain ⟨hnum, hden⟩ := prod_eq_two_mul_and_self hn
  have hnum' : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast hnum
  have hden' : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    exact_mod_cast hden
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hbase : (p : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [add_div, div_self (pow_ne_zero _ hbase), add_comm]
    _ = 2 := by
      rw [Finset.prod_div_distrib, hnum', hden', mul_div_assoc,
        div_self (Nat.cast_ne_zero.mpr hn.2.ne'), mul_one]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro n hn S hS hlarge h3 h5 h7 h19 h31 h223 h607 ha
  have hn0 : n ≠ 0 := hn.2.ne'
  let T : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  let f (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p
  let g (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  have hT : T ⊆ n.primeFactors := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, by assumption, hn0⟩
  have hTS : Disjoint T S := by
    refine Finset.disjoint_left.mpr fun p hp hs => ?_
    have hlt : p < 2100 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (not_lt_of_ge (hlarge p hs)) hlt
  have hSsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hprime, _, hsq⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (hval.symm ▸ ha)
  have h2T : 2 ∉ T := by decide
  have h2S : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  have h2not : 2 ∉ T ∪ S := by simp [h2T, h2S]
  have hsub : insert 2 (T ∪ S) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨h2, Finset.union_subset hT hSsub⟩
  have hsimple {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) : f p = g p := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := (hprime.dvd_iff_one_le_factorization hn0).mp hdvd
    have hlt : ¬ 2 ≤ n.factorization p :=
      fun h => hpS ((hS p).mpr ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    have hexp : n.factorization p = 1 :=
      le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos
    simp only [f, g, hexp, pow_one]
  have hsmall : ∏ p ∈ T, f p = (8388608 / 4196191 : ℚ) := by
    rw [Finset.prod_congr rfl (fun p hp => hsimple (hT hp)
      (fun he => h2T (he ▸ hp)) (fun hs => Finset.disjoint_left.mp hTS hp hs))]
    norm_num [T, g, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]
  let R := n.primeFactors \ insert 2 (T ∪ S)
  have hrest : ∏ p ∈ R, f p = ∏ p ∈ R, g p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpf, hout⟩ := Finset.mem_sdiff.mp hp
    exact hsimple hpf (fun he => hout (he ▸ Finset.mem_insert_self _ _))
      (fun hs => hout (Finset.mem_insert_of_mem (Finset.mem_union_right T hs)))
  have hsplit : (8388608 / 4196191 : ℚ) *
      (f 2 * (∏ z ∈ S, f z) * (∏ p ∈ R, g p)) = 2 := by
    calc
      _ = (∏ p ∈ R, f p) * (∏ p ∈ insert 2 (T ∪ S), f p) := by
        rw [hrest, Finset.prod_insert h2not, Finset.prod_union hTS, hsmall]
        ac_rfl
      _ = ∏ p ∈ n.primeFactors, f p := Finset.prod_sdiff hsub
      _ = 2 := abundancy_product hn
  change (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (∏ z ∈ S, f z) * (∏ p ∈ R, g p) = _
  have hf2 : f 2 = 1 + 1 / (2 : ℚ) ^ padicValNat 2 n := by simp [f, hval]
  rw [← hf2]
  rw [show (4196191 / 4194304 : ℚ) = 2 / (8388608 / 4196191) by norm_num]
  exact (eq_div_iff_mul_eq (by norm_num)).mpr ((mul_comm _ _).trans hsplit)
