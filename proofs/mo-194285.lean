import OMAStatements.S_mo_194285
import Mathlib

/-!
Disproof of the statement of mo-194285 (thin sequences with good counting properties).

Credit. The sieve upper bound (the namespace OMA.P_mo_194285.Sel below, ending with the lemma
selberg_interval_upper, a Selberg upper bound for an interval sifted by all primes up to sqrt w)
is adapted unchanged, apart from the namespace name, from the merged proof file
proofs/Erdos360.erdos_360.R1.H4.R1.H1.lean of this repository (namespace Erdos360H1Part3a;
author in the git history: Kevin). The rest (the bridge to x-rough numbers and the disproof
itself) was written by a Claude Opus worker of this account.
-/

section -- Erdos360_H1_part3a.lean
open Finset Real Nat ArithmeticFunction BoundingSieve
open scoped BigOperators ArithmeticFunction.Moebius Classical

namespace OMA.P_mo_194285.Sel

private lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [Finset.prod_insert hp]
    have hp_pr := hP p (Finset.mem_insert_self p P)
    have hP_pr : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr := hP_pr q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (hp_pr.coprime_iff_not_dvd).mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih hP_pr⟩

private noncomputable def invId : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (d : ℝ)⁻¹
  map_zero' := by simp

private lemma invId_mult : invId.IsMultiplicative := by
  constructor
  · simp [invId]
  · intro m n _
    dsimp [invId]
    by_cases hm : m = 0
    · simp [hm]
    · by_cases hn : n = 0
      · simp [hn]
      · have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, mul_inv]

private lemma invId_apply_of_ne_zero {d : ℕ} (hd : d ≠ 0) : invId d = (d : ℝ)⁻¹ := by
  simp [invId, hd]

private lemma sum_moebius_dvd_of_squarefree {P l m : ℕ} (hP : Squarefree P) (hmP : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
  have hm_sq : Squarefree m := Squarefree.squarefree_of_dvd hmP hP
  by_cases hlm : l ∣ m
  · have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
    have hcop : Nat.Coprime l (m / l) :=
      Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hlm])
    have hbij : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
        ∑ k ∈ (m / l).divisors, (μ (l * k) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        refine ⟨?_, Nat.div_ne_zero_iff.mpr ⟨hl0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hlm⟩⟩
        obtain ⟨c, hc⟩ := hd.2.2
        refine ⟨c, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0)
        rw [Nat.mul_div_cancel' hlm, ← mul_assoc, Nat.mul_div_cancel' hd.2.1, hc]
      · intro d1 hd1 d2 hd2 heq
        simp only [Finset.mem_filter] at hd1 hd2
        rw [← Nat.mul_div_cancel' hd1.2.1, ← Nat.mul_div_cancel' hd2.2.1, heq]
      · intro k hk
        rw [Nat.mem_divisors] at hk
        refine ⟨l * k, ?_, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hl0)⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hlk_dvd_m : l * k ∣ m := by
          have := mul_dvd_mul_left l hk.1
          rwa [Nat.mul_div_cancel' hlm] at this
        exact ⟨⟨hlk_dvd_m.trans hmP, hP0⟩, dvd_mul_right l k, hlk_dvd_m⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        rw [Nat.mul_div_cancel' hd.2.1]
    rw [hbij]
    have hmul : ∀ k ∈ (m / l).divisors, (μ (l * k) : ℝ) = (μ l : ℝ) * (μ k : ℝ) := by
      intro k hk
      have hcop_lk : Nat.Coprime l k := hcop.coprime_dvd_right (Nat.mem_divisors.mp hk).1
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_lk]
      push_cast; rfl
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hzeta : ∑ k ∈ (m / l).divisors, (μ k : ℝ) = if m / l = 1 then 1 else 0 := by
      have h1 : (∑ k ∈ (m / l).divisors, μ k : ℤ) = if m / l = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ => f (m / l)) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
      push_cast at h2
      simpa using h2
    rw [hzeta]
    have heq_iff : m / l = 1 ↔ l = m := by
      constructor
      · intro h1; have := Nat.mul_div_cancel' hlm; rw [h1, mul_one] at this; exact this
      · intro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hl0)
    by_cases h : l = m
    · rw [if_pos (heq_iff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt heq_iff.mp h), if_neg h, mul_zero]
  · rw [if_neg (fun h => hlm (by rw [h]))]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    rintro ⟨hld, hdm⟩
    exact hlm (hld.trans hdm)

private lemma moebius_sq_of_squarefree {l : ℕ} (hl : Squarefree l) : ((μ l : ℝ) ^ 2) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hl]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma card_Ioc_filter_dvd (a b d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ioc a b).filter (fun q => d ∣ q)).card = b / d - a / d := by
  have hsub : ∀ n : ℕ, ((Finset.Ioc 0 n).filter (fun q => d ∣ q)).card = n / d := by
    intro n
    have heq : (Finset.Ioc 0 n).filter (fun q => d ∣ q) = (Finset.Icc 1 (n / d)).image (fun m => d * m) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hq0, hqn⟩, m, rfl⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0; simp [show m = 0 by omega] at hq0
        · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd hm1, ?_⟩, m, rfl⟩
        have := (Nat.le_div_iff_mul_le hd).mp hmn; linarith
    rw [heq, Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hd h)]
    simp
  by_cases hab : a ≤ b
  · have hsdiff : (Finset.Ioc a b).filter (fun q => d ∣ q) =
        ((Finset.Ioc 0 b).filter (fun q => d ∣ q)) \ ((Finset.Ioc 0 a).filter (fun q => d ∣ q)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]; omega
    have hsub' : (Finset.Ioc 0 a).filter (fun q => d ∣ q) ⊆ (Finset.Ioc 0 b).filter (fun q => d ∣ q) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢; exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub', hsub b, hsub a]
  · have h1 : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : b / d ≤ a / d := Nat.div_le_div_right (by omega)
    rw [h1, Finset.filter_empty, Finset.card_empty]
    omega

private lemma log_succ_le_harmonic (K : ℕ) (hK : 1 ≤ K) :
    Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    have := Real.log_two_lt_d9; push_cast; linarith
  | succ k hk ih =>
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hk1pos.ne']
      have h := Real.log_le_sub_one_of_pos (show 0 < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- Selberg upper bound on an interval `Ioc a b` sifted by all primes `p ≤ √w`. -/
lemma selberg_interval_upper {a b : ℕ} (hab : a ≤ b) {w : ℝ} (hw : 4 ≤ w) :
    (((Finset.Ioc a b).filter (fun q => ∀ p ∈ (Finset.Icc 1 ⌊Real.sqrt w⌋₊).filter Nat.Prime, ¬ p ∣ q)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) / Real.log (Real.sqrt w) + w := by
  set y : ℝ := Real.sqrt w
  have hy2 : 2 ≤ y := by
    dsimp [y]; rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  set K : ℕ := ⌊y⌋₊
  have hK2 : 2 ≤ K := Nat.le_floor hy2
  have hK_le : (K : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_K1 : y < (K : ℝ) + 1 := Nat.lt_floor_add_one y
  set P : Finset ℕ := (Finset.Icc 1 K).filter Nat.Prime
  set prodP : ℕ := ∏ p ∈ P, p
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hprodP_sq : Squarefree prodP := squarefree_prod_primes P hP_prime
  have hprodP_ne : prodP ≠ 0 := hprodP_sq.ne_zero
  let s : SelbergSieve := {
    support := Finset.Ioc a b
    prodPrimes := prodP
    prodPrimes_squarefree := hprodP_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := ((b - a : ℕ) : ℝ)
    nu := invId
    nu_mult := invId_mult
    nu_pos_of_prime := fun p hp _ => by
      rw [invId_apply_of_ne_zero hp.ne_zero]
      exact inv_pos.mpr (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp _ => by
      rw [invId_apply_of_ne_zero hp.ne_zero]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    level := y
    one_le_level := hy1
  }
  -- Identify siftedSum with the filtered cardinality
  have hsifted_eq : s.toBoundingSieve.siftedSum =
      (((Finset.Ioc a b).filter (fun q => ∀ p ∈ P, ¬ p ∣ q)).card : ℝ) := by
    unfold BoundingSieve.siftedSum
    dsimp only [s]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hcop⟩
      refine ⟨hq, fun p hp hdvd => ?_⟩
      have hpd : p ∣ prodP := Finset.dvd_prod_of_mem id hp
      have hp_pr := hP_prime p hp
      exact (hp_pr.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hpd)) hdvd
    · rintro ⟨hq, hndvd⟩
      refine ⟨hq, Nat.Coprime.prod_left fun p hp => ?_⟩
      exact (hP_prime p hp).coprime_iff_not_dvd.mpr (hndvd p hp)
  -- Selberg denominator G
  let Lset (d : ℕ) : Finset ℕ := prodP.divisors.filter (fun l : ℕ => d ∣ l ∧ (l : ℝ) ≤ y)
  let G : ℝ := ∑ l ∈ Lset 1, s.toBoundingSieve.selbergTerms l
  -- Step 1: Lower bound G ≥ log y
  have hG_ge_log : Real.log y ≤ G := by
    have hlog_le : Real.log y ≤ ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) :=
      (Real.log_le_log hy_pos (by push_cast; exact hy_lt_K1.le)).trans (log_succ_le_harmonic K (by omega))
    -- Group m ∈ Icc 1 K by radical rad(m) = ∏ p ∈ m.primeFactors, p
    let rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
    have hrad_mem : ∀ m ∈ Finset.Icc 1 K, rad m ∈ Lset 1 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
      have hsub_P : m.primeFactors ⊆ P := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, ?_⟩,
          Nat.prime_of_mem_primeFactors hp⟩
        exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hmK
      have hrad_dvd_P : rad m ∣ prodP := Finset.prod_dvd_prod_of_subset m.primeFactors P (fun p : ℕ => p) hsub_P
      have hrad_dvd_m : rad m ∣ m := Nat.prod_primeFactors_dvd m
      have hrad_le_K : rad m ≤ K := (Nat.le_of_dvd (by omega) hrad_dvd_m).trans hmK
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, hprodP_ne⟩, one_dvd _, ?_⟩
      exact (by exact_mod_cast hrad_le_K : (rad m : ℝ) ≤ (K : ℝ)).trans hK_le
    have hgroup : ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) =
        ∑ l ∈ Lset 1, ∑ m ∈ (Finset.Icc 1 K).filter (fun m => rad m = l), (1 : ℝ) / (m : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    have hfiber : ∀ l ∈ Lset 1,
        ∑ m ∈ (Finset.Icc 1 K).filter (fun m => rad m = l), (1 : ℝ) / (m : ℝ) ≤
          s.toBoundingSieve.selbergTerms l := by
      intro l hl
      have hlP : l ∣ prodP := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
      have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hlP hprodP_sq
      have hl_ne : l ≠ 0 := hl_sq.ne_zero
      -- selbergTerms l = ∏ p ∈ l.primeFactors, (1 / (p - 1))
      have hsel_eq : s.toBoundingSieve.selbergTerms l =
          ∏ p ∈ l.primeFactors, (1 / ((p : ℝ) - 1)) := by
        rw [BoundingSieve.selbergTerms_apply]
        have hnu_eq : s.toBoundingSieve.nu l = ∏ p ∈ l.primeFactors, (1 / (p : ℝ)) := by
          rw [← BoundingSieve.prod_primeFactors_nu hlP]
          refine Finset.prod_congr rfl fun p hp => ?_
          dsimp [s]; rw [invId_apply_of_ne_zero (Nat.prime_of_mem_primeFactors hp).ne_zero, one_div]
        rw [hnu_eq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
        dsimp [s]; rw [invId_apply_of_ne_zero hp_pr.ne_zero]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [hsel_eq]
      -- Each p ∈ l.primeFactors has ∑_{e=1}^K (1/p)^e ≤ 1/(p-1)
      have hgeom_p : ∀ p ∈ l.primeFactors,
          ∑ e : Fin K, (1 / (p : ℝ)) ^ (e.1 + 1) ≤ 1 / ((p : ℝ) - 1) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        set r : ℝ := 1 / (p : ℝ)
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
        have hsum_eq : ∑ e : Fin K, r ^ (e.1 + 1) = r * ∑ e ∈ Finset.range K, r ^ e := by
          rw [Fin.sum_univ_eq_sum_range (fun e => r ^ (e + 1)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hsum_eq, geom_sum_eq hr1.ne]
        have h1 : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [h1]
        calc r * ((1 - r ^ K) / (1 - r)) ≤ r * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) (by linarith)) hr0
          _ = 1 / ((p : ℝ) - 1) := by dsimp [r]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      have hprod_le : ∏ p ∈ l.primeFactors, (∑ e : Fin K, (1 / (p : ℝ)) ^ (e.1 + 1)) ≤
          ∏ p ∈ l.primeFactors, (1 / ((p : ℝ) - 1)) :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom_p
      set Ql := l.primeFactors
      have hexpand : ∏ p ∈ Ql, (∑ e : Fin K, (1 / (p : ℝ)) ^ (e.1 + 1)) =
          ∑ f : (Ql → Fin K), ∏ p : Ql, (1 / (p.1 : ℝ)) ^ ((f p).1 + 1) := by
        rw [← Finset.prod_coe_sort Ql, Fintype.prod_sum]
      rw [hexpand] at hprod_le
      -- Inject fiber into (Ql → Fin K) via m ↦ (fun p => ⟨m.factorization p - 1, ...⟩)
      set Fib := (Finset.Icc 1 K).filter (fun m => rad m = l)
      have hpf_eq : ∀ m ∈ Fib, m.primeFactors = Ql := by
        intro m hm
        have hrad_eq : rad m = l := (Finset.mem_filter.mp hm).2
        have h1 : (rad m).primeFactors = m.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, ne_eq]
          have hrad0 : rad m ≠ 0 := hrad_eq ▸ hl_ne
          have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
          constructor
          · rintro ⟨hp, hpdvd, _⟩
            have hmem := (hp.prime.dvd_finsetProd_iff id).mp hpdvd
            obtain ⟨q, hq, hpq⟩ := hmem
            have hq_pr := Nat.prime_of_mem_primeFactors hq
            have heq := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
            subst heq; exact ⟨hp, Nat.dvd_of_mem_primeFactors hq, hm0⟩
          · rintro ⟨hp, hpdvd, _⟩
            exact ⟨hp, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm0⟩), hrad0⟩
        rw [← h1, hrad_eq]
      let fMap : (m : ℕ) → (m ∈ Fib) → (Ql → Fin K) := fun m hm p =>
        ⟨m.factorization p.1 - 1, by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hmK : m ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have hp_m : p.1 ∈ m.primeFactors := by rw [hpf_eq m hm]; exact p.2
          have hp_pr := Nat.prime_of_mem_primeFactors hp_m
          have hpos : 1 ≤ m.factorization p.1 :=
            hp_pr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_m)
          have hpow : p.1 ^ (m.factorization p.1) ≤ m :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
          have hlt : m.factorization p.1 < p.1 ^ (m.factorization p.1) :=
            Nat.lt_pow_self hp_pr.one_lt
          omega⟩
      have hInj : ∀ m1 hm1 m2 hm2, fMap m1 hm1 = fMap m2 hm2 → m1 = m2 := by
        intro m1 hm1 m2 hm2 heq
        have hm10 : m1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1; omega
        have hm20 : m2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1; omega
        have hfac : m1.factorization = m2.factorization := by
          ext p
          by_cases hp : p ∈ Ql
          · have h1 : p ∈ m1.primeFactors := by rw [hpf_eq m1 hm1]; exact hp
            have h2 : p ∈ m2.primeFactors := by rw [hpf_eq m2 hm2]; exact hp
            have hpos1 : 1 ≤ m1.factorization p :=
              (Nat.prime_of_mem_primeFactors h1).factorization_pos_of_dvd hm10 (Nat.dvd_of_mem_primeFactors h1)
            have hpos2 : 1 ≤ m2.factorization p :=
              (Nat.prime_of_mem_primeFactors h2).factorization_pos_of_dvd hm20 (Nat.dvd_of_mem_primeFactors h2)
            have hsub := congrArg Fin.val (congrFun heq ⟨p, hp⟩)
            dsimp [fMap] at hsub; omega
          · have h1 : p ∉ m1.primeFactors := fun h => hp ((hpf_eq m1 hm1) ▸ h)
            have h2 : p ∉ m2.primeFactors := fun h => hp ((hpf_eq m2 hm2) ▸ h)
            have hz1 : m1.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            have hz2 : m2.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            rw [hz1, hz2]
        exact Nat.factorization_inj hm10 hm20 hfac
      have hVal : ∀ m hm, ∏ p : Ql, (1 / (p.1 : ℝ)) ^ ((fMap m hm p).1 + 1) = (1 : ℝ) / (m : ℝ) := by
        intro m hm
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hprod_m : ∏ p ∈ Ql, p ^ (m.factorization p) = m := by
          rw [← hpf_eq m hm]; exact Nat.prod_factorization_pow_eq_self hm0
        have hexp_eq : ∀ p : Ql, (fMap m hm p).1 + 1 = m.factorization p.1 := by
          intro p
          have h1 : p.1 ∈ m.primeFactors := by rw [hpf_eq m hm]; exact p.2
          have hpos : 1 ≤ m.factorization p.1 :=
            (Nat.prime_of_mem_primeFactors h1).factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors h1)
          dsimp [fMap]; omega
        simp_rw [hexp_eq]
        rw [Finset.prod_coe_sort Ql (fun p => (1 / (p : ℝ)) ^ (m.factorization p))]
        simp only [one_div, inv_pow, Finset.prod_inv_distrib]
        congr 1; exact_mod_cast hprod_m
      have hfib_le : ∑ m ∈ Fib, (1 : ℝ) / (m : ℝ) ≤
          ∑ f : (Ql → Fin K), ∏ p : Ql, (1 / (p.1 : ℝ)) ^ ((f p).1 + 1) := by
        calc ∑ m ∈ Fib, (1 : ℝ) / (m : ℝ)
            = ∑ m ∈ Fib.attach, ∏ p : Ql, (1 / (p.1 : ℝ)) ^ ((fMap m.1 m.2 p).1 + 1) := by
                rw [← Finset.sum_attach Fib]
                exact Finset.sum_congr rfl fun m _ => (hVal m.1 m.2).symm
          _ = ∑ f ∈ Fib.attach.image (fun m => fMap m.1 m.2),
                ∏ p : Ql, (1 / (p.1 : ℝ)) ^ ((f p).1 + 1) := by
                rw [Finset.sum_image]
                intro a _ b _ h; exact Subtype.ext (hInj a.1 a.2 b.1 b.2 h)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      exact hfib_le.trans hprod_le
    exact hlog_le.trans (hgroup.trans_le (Finset.sum_le_sum hfiber))
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hG_pos : 0 < G := lt_of_lt_of_le hlog_pos hG_ge_log
  -- Step 2: Optimal Selberg weights
  let w_sel (d : ℕ) : ℝ :=
    if d ∣ prodP ∧ (d : ℝ) ≤ y then
      (μ d : ℝ) / (s.toBoundingSieve.nu d * G) * (∑ l ∈ Lset d, s.toBoundingSieve.selbergTerms l)
    else 0
  have hw1 : w_sel 1 = 1 := by
    dsimp [w_sel]
    rw [if_pos ⟨one_dvd prodP, by push_cast; exact hy1⟩]
    have hnu1 : s.toBoundingSieve.nu 1 = 1 := s.toBoundingSieve.nu_mult.map_one
    rw [hnu1, ArithmeticFunction.moebius_apply_one, Int.cast_one]
    change (1 : ℝ) / (1 * G) * G = 1
    field_simp [hG_pos.ne']
  -- Step 3: Diagonalized mainSum = 1 / G
  have hmain : s.toBoundingSieve.mainSum (lambdaSquared w_sel) = 1 / G := by
    rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq w_sel]
    have hinner : ∀ l ∈ prodP.divisors,
        (∑ d ∈ prodP.divisors, if l ∣ d then s.toBoundingSieve.nu d * w_sel d else 0) =
          if (l : ℝ) ≤ y then (μ l : ℝ) * s.toBoundingSieve.selbergTerms l / G else 0 := by
      intro l hl
      have hlP : l ∣ prodP := (Nat.mem_divisors.mp hl).1
      have hterm : ∀ d ∈ prodP.divisors,
          (if l ∣ d then s.toBoundingSieve.nu d * w_sel d else 0) =
            ∑ m ∈ Lset 1, if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.toBoundingSieve.selbergTerms m / G else 0 := by
        intro d hd
        have hdP : d ∣ prodP := (Nat.mem_divisors.mp hd).1
        have hnu_ne : s.toBoundingSieve.nu d ≠ 0 := BoundingSieve.nu_ne_zero hdP
        by_cases hld : l ∣ d
        · rw [if_pos hld]
          dsimp [w_sel]
          by_cases hdy : (d : ℝ) ≤ y
          · rw [if_pos ⟨hdP, hdy⟩]
            have hsimp : s.toBoundingSieve.nu d * ((μ d : ℝ) / (s.toBoundingSieve.nu d * G) *
                ∑ m ∈ Lset d, s.toBoundingSieve.selbergTerms m) =
                ∑ m ∈ Lset d, (μ d : ℝ) * s.toBoundingSieve.selbergTerms m / G := by
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              field_simp [hnu_ne, hG_pos.ne']
            rw [hsimp, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext m
            simp only [Lset, Finset.mem_filter, one_dvd, true_and]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, hld, h2⟩, fun ⟨⟨h1, h3⟩, _, h2⟩ => ⟨h1, h2, h3⟩⟩
          · rw [if_neg (fun h => hdy h.2), mul_zero]
            symm
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [if_neg]
            rintro ⟨_, hdm⟩
            have hm_le : (m : ℝ) ≤ y := (Finset.mem_filter.mp hm).2.2
            have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodP_ne (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1)
            have hd_le_m : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm_pos hdm
            exact hdy (hd_le_m.trans hm_le)
        · rw [if_neg hld]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [if_neg]; rintro ⟨h, _⟩; exact hld h
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap : ∀ m ∈ Lset 1,
          (∑ d ∈ prodP.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.toBoundingSieve.selbergTerms m / G else 0) =
            if l = m then (μ l : ℝ) * s.toBoundingSieve.selbergTerms l / G else 0 := by
        intro m hm
        have hmP : m ∣ prodP := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
        have hpull : (∑ d ∈ prodP.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.toBoundingSieve.selbergTerms m / G else 0) =
            (∑ d ∈ prodP.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.toBoundingSieve.selbergTerms m / G) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
        rw [hpull, sum_moebius_dvd_of_squarefree hprodP_sq hmP]
        split_ifs with heq
        · subst heq; ring
        · ring
      rw [Finset.sum_congr rfl hswap]
      by_cases hly : (l : ℝ) ≤ y
      · rw [if_pos hly]
        have hlL : l ∈ Lset 1 := Finset.mem_filter.mpr ⟨hl, one_dvd l, hly⟩
        rw [Finset.sum_eq_single l]
        · rw [if_pos rfl]
        · intro m _ hml; rw [if_neg (Ne.symm hml)]
        · intro h; exact absurd hlL h
      · rw [if_neg hly]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [if_neg]
        rintro rfl
        exact hly (Finset.mem_filter.mp hm).2.2
    have hsum_eq : ∑ l ∈ prodP.divisors, (s.toBoundingSieve.selbergTerms l)⁻¹ *
          (∑ d ∈ prodP.divisors, if l ∣ d then s.toBoundingSieve.nu d * w_sel d else 0) ^ 2 =
        ∑ l ∈ Lset 1, s.toBoundingSieve.selbergTerms l / G ^ 2 := by
      have h1 : ∀ l ∈ prodP.divisors,
          (s.toBoundingSieve.selbergTerms l)⁻¹ *
            (∑ d ∈ prodP.divisors, if l ∣ d then s.toBoundingSieve.nu d * w_sel d else 0) ^ 2 =
          if (l : ℝ) ≤ y then s.toBoundingSieve.selbergTerms l / G ^ 2 else 0 := by
        intro l hl
        rw [hinner l hl]
        split_ifs with hly
        · have hlP : l ∣ prodP := (Nat.mem_divisors.mp hl).1
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hlP hprodP_sq
          have hpos : s.toBoundingSieve.selbergTerms l ≠ 0 := (BoundingSieve.selbergTerms_pos hlP).ne'
          have hμ2 := moebius_sq_of_squarefree hl_sq
          have hcalc : (s.toBoundingSieve.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.toBoundingSieve.selbergTerms l / G) ^ 2 =
              ((μ l : ℝ) ^ 2) * (s.toBoundingSieve.selbergTerms l / G ^ 2) := by
            field_simp [hpos, hG_pos.ne']
          rw [hcalc, hμ2, one_mul]
        · simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext l; simp only [Lset, Finset.mem_filter, one_dvd, true_and]
    rw [hsum_eq]
    have hdiv : ∑ l ∈ Lset 1, s.toBoundingSieve.selbergTerms l / G ^ 2 = G / G ^ 2 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]; rfl
    rw [hdiv]
    field_simp [hG_pos.ne']
  -- Step 4: Bound |w_sel d| ≤ 1 for all d
  have hw_abs : ∀ d : ℕ, |w_sel d| ≤ 1 := by
    intro d
    dsimp [w_sel]
    split_ifs with hcond
    · obtain ⟨hdP, hdy⟩ := hcond
      have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hprodP_sq
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
      have hnu_pos : 0 < s.toBoundingSieve.nu d := BoundingSieve.nu_pos_of_dvd_prodPrimes hdP
      have hμ_abs : |(μ d : ℝ)| = 1 := by
        have hsq := moebius_sq_of_squarefree hd_sq
        nlinarith [sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
      have hsum_nn : 0 ≤ ∑ l ∈ Lset d, s.toBoundingSieve.selbergTerms l :=
        Finset.sum_nonneg fun l hl => (BoundingSieve.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1).le
      rw [abs_mul, abs_div, hμ_abs, abs_of_pos (mul_pos hnu_pos hG_pos), abs_of_nonneg hsum_nn]
      -- Show (s.nu d)⁻¹ * ∑ l ∈ Lset d, g l ≤ G
      let Kset := prodP.divisors.filter (fun k : ℕ => Nat.Coprime d k ∧ (d * k : ℝ) ≤ y)
      have hL_eq : ∑ l ∈ Lset d, s.toBoundingSieve.selbergTerms l =
          s.toBoundingSieve.selbergTerms d * ∑ k ∈ Kset, s.toBoundingSieve.selbergTerms k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Lset, Kset, Finset.mem_filter, Nat.mem_divisors] at hl ⊢
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 hprodP_sq
          have hcop : Nat.Coprime d (l / d) :=
            Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hl.2.1])
          refine ⟨⟨(Nat.div_dvd_of_dvd hl.2.1).trans hl.1.1, hprodP_ne⟩, hcop, ?_⟩
          have hmul : d * (l / d) = l := Nat.mul_div_cancel' hl.2.1
          have hcast : (d : ℝ) * ((l / d : ℕ) : ℝ) = (l : ℝ) := by exact_mod_cast hmul
          linarith [hl.2.2]
        · intro l1 hl1 l2 hl2 heq
          have h1 := (Finset.mem_filter.mp hl1).2.1
          have h2 := (Finset.mem_filter.mp hl2).2.1
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro k hk
          simp only [Kset, Lset, Finset.mem_filter, Nat.mem_divisors] at hk ⊢
          refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
          have hdk_dvd : d * k ∣ prodP := hk.2.1.mul_dvd_of_dvd_of_dvd hdP hk.1.1
          refine ⟨⟨hdk_dvd, hprodP_ne⟩, dvd_mul_right d k, ?_⟩
          have hcast : ((d * k : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) := by push_cast; rfl
          linarith [hk.2.2]
        · intro l hl
          have hld := (Finset.mem_filter.mp hl).2.1
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1 hprodP_sq
          have hcop : Nat.Coprime d (l / d) :=
            Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hld])
          rw [← s.toBoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop,
            Nat.mul_div_cancel' hld]
      have hgd_nu := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := s.toBoundingSieve) hdP
      have hprod_le_G : (s.toBoundingSieve.selbergTerms d * (s.toBoundingSieve.nu d)⁻¹) *
          ∑ k ∈ Kset, s.toBoundingSieve.selbergTerms k ≤ G := by
        rw [← hgd_nu, ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hprodP_ne hdP,
          Finset.sum_mul]
        have hstep : ∑ e ∈ d.divisors, s.toBoundingSieve.selbergTerms e *
              ∑ k ∈ Kset, s.toBoundingSieve.selbergTerms k =
            ∑ p ∈ d.divisors ×ˢ Kset, s.toBoundingSieve.selbergTerms (p.1 * p.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hed : e ∣ d := (Nat.mem_divisors.mp he).1
          have hcop_dk : Nat.Coprime d k := (Finset.mem_filter.mp hk).2.1
          exact (s.toBoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (hcop_dk.coprime_dvd_left hed)).symm
        rw [hstep]
        have hInj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ Kset : Finset (ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Kset, Finset.mem_filter] at hp1 hp2
          have he1 : Nat.gcd (p1.1 * p1.2) d = p1.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel p1.1 hp1.2.2.1.symm, Nat.gcd_eq_left hp1.1.1]
          have he2 : Nat.gcd (p2.1 * p2.2) d = p2.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel p2.1 hp2.2.2.1.symm, Nat.gcd_eq_left hp2.1.1]
          have hf1 : p1.1 = p2.1 := by rw [← he1, heq, he2]
          have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 hd_pos
          have hf2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hf1 ▸ heq)
          exact Prod.ext hf1 hf2
        have hsub : (d.divisors ×ˢ Kset).image (fun p => p.1 * p.2) ⊆ Lset 1 := by
          intro m hm
          obtain ⟨⟨e, k⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
          simp only [Finset.mem_product, Nat.mem_divisors, Kset, Finset.mem_filter] at hmem
          have hed : e ∣ d := hmem.1.1
          have hcop_ek : Nat.Coprime e k := hmem.2.2.1.coprime_dvd_left hed
          have hek_dvd : e * k ∣ prodP := hcop_ek.mul_dvd_of_dvd_of_dvd (hed.trans hdP) hmem.2.1.1
          have he_le_d : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd_pos hed
          have hle_y : ((e * k : ℕ) : ℝ) ≤ y := by
            push_cast
            calc (e : ℝ) * (k : ℝ) ≤ (d : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right he_le_d (Nat.cast_nonneg k)
              _ ≤ y := hmem.2.2.2
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hek_dvd, hprodP_ne⟩, one_dvd _, hle_y⟩
        rw [← Finset.sum_image (fun a ha b hb h => hInj ha hb h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ =>
          (BoundingSieve.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1).le)
      rw [hL_eq]
      have hrearr : 1 / (s.toBoundingSieve.nu d * G) *
          (s.toBoundingSieve.selbergTerms d * ∑ k ∈ Kset, s.toBoundingSieve.selbergTerms k) =
          ((s.toBoundingSieve.selbergTerms d * (s.toBoundingSieve.nu d)⁻¹) *
            ∑ k ∈ Kset, s.toBoundingSieve.selbergTerms k) / G := by
        field_simp [hnu_pos.ne', hG_pos.ne']
      rw [hrearr, div_le_one hG_pos]
      exact hprod_le_G
    · norm_num
  -- Step 5: Remainder bound |s.rem d| ≤ 1 for d ∣ prodP
  have hrem_le : ∀ d ∈ prodP.divisors, |s.toBoundingSieve.rem d| ≤ 1 := by
    intro d hd
    have hdP : d ∣ prodP := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodP_ne hdP)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    dsimp [BoundingSieve.rem, BoundingSieve.multSum, s]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_Ioc_filter_dvd a b d hd1,
      invId_apply_of_ne_zero (by omega)]
    have ha_lo : (a : ℝ) / d - 1 < ((a / d : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := a) (b := d) hd1
      have hcast : (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith
    have ha_hi : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self a d
    have hb_lo : (b : ℝ) / d - 1 < ((b / d : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := b) (b := d) hd1
      have hcast : (b : ℝ) < ((b / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith
    have hb_hi : ((b / d : ℕ) : ℝ) ≤ (b : ℝ) / d := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self b d
    have hdiv_le : a / d ≤ b / d := Nat.div_le_div_right hab
    rw [Nat.cast_sub hdiv_le, Nat.cast_sub hab, abs_le]
    have hinv_eq : (d : ℝ)⁻¹ * ((b : ℝ) - (a : ℝ)) = (b : ℝ) / d - (a : ℝ) / d := by
      field_simp [hdpos.ne']
    rw [hinv_eq]
    constructor <;> linarith
  -- Step 6: Error sum bound errSum ≤ w
  have herr_le : s.toBoundingSieve.errSum (lambdaSquared w_sel) ≤ w := by
    unfold BoundingSieve.errSum
    have h1 : ∑ d ∈ prodP.divisors, |lambdaSquared w_sel d| * |s.toBoundingSieve.rem d| ≤
        ∑ d ∈ prodP.divisors, |lambdaSquared w_sel d| :=
      Finset.sum_le_sum fun d hd => by
        calc |lambdaSquared w_sel d| * |s.toBoundingSieve.rem d|
            ≤ |lambdaSquared w_sel d| * 1 := mul_le_mul_of_nonneg_left (hrem_le d hd) (abs_nonneg _)
          _ = |lambdaSquared w_sel d| := mul_one _
    have h2 : ∀ d ∈ prodP.divisors, |lambdaSquared w_sel d| ≤
        ∑ d1 ∈ prodP.divisors, ∑ d2 ∈ prodP.divisors,
          if d = Nat.lcm d1 d2 then |w_sel d1| * |w_sel d2| else 0 := by
      intro d hd
      unfold lambdaSquared
      calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w_sel d1 * w_sel d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w_sel d1 * w_sel d2 else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, |if d = Nat.lcm d1 d2 then w_sel d1 * w_sel d2 else 0| :=
            Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then |w_sel d1| * |w_sel d2| else 0 := by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
            split_ifs <;> simp [abs_mul]
        _ ≤ ∑ d1 ∈ prodP.divisors, ∑ d2 ∈ prodP.divisors,
              if d = Nat.lcm d1 d2 then |w_sel d1| * |w_sel d2| else 0 := by
            have hsub_d : d.divisors ⊆ prodP.divisors :=
              Nat.divisors_subset_of_dvd hprodP_ne (Nat.mem_divisors.mp hd).1
            refine (Finset.sum_le_sum fun d1 _ => Finset.sum_le_sum_of_subset_of_nonneg hsub_d
              (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_d
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have h3 : ∑ d ∈ prodP.divisors, ∑ d1 ∈ prodP.divisors, ∑ d2 ∈ prodP.divisors,
          (if d = Nat.lcm d1 d2 then |w_sel d1| * |w_sel d2| else 0) =
        (∑ d1 ∈ prodP.divisors, |w_sel d1|) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ d1 ∈ prodP.divisors,
          (∑ d ∈ prodP.divisors, ∑ d2 ∈ prodP.divisors,
            if d = Nat.lcm d1 d2 then |w_sel d1| * |w_sel d2| else 0) =
          |w_sel d1| * ∑ d2 ∈ prodP.divisors, |w_sel d2| := by
        intro d1 hd1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d2 hd2 => ?_
        have hlcm_mem : Nat.lcm d1 d2 ∈ prodP.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hd1).1 (Nat.mem_divisors.mp hd2).1, hprodP_ne⟩
        rw [Finset.sum_ite_eq' prodP.divisors (Nat.lcm d1 d2), if_pos hlcm_mem]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sq]
    have h4 : ∑ d1 ∈ prodP.divisors, |w_sel d1| ≤ y := by
      have hsub : Lset 1 ⊆ Finset.Icc 1 K := by
        intro d hd
        simp only [Lset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
        exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodP_ne hd.1.1), Nat.le_floor hd.2.2⟩
      have hsupp : ∑ d1 ∈ prodP.divisors, |w_sel d1| = ∑ d1 ∈ Lset 1, |w_sel d1| := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun l : ℕ => 1 ∣ l ∧ (l : ℝ) ≤ y) prodP.divisors)]
        intro d hd hnot
        have hgt : ¬ (d : ℝ) ≤ y := by
          intro hle; exact hnot (Finset.mem_filter.mpr ⟨hd, one_dvd d, hle⟩)
        have h0 : w_sel d = 0 := by dsimp [w_sel]; rw [if_neg (fun h => hgt h.2)]
        simp [h0]
      rw [hsupp]
      calc ∑ d1 ∈ Lset 1, |w_sel d1| ≤ ∑ _d1 ∈ Lset 1, (1 : ℝ) := Finset.sum_le_sum fun d1 _ => hw_abs d1
        _ = ((Lset 1).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 K).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (K : ℝ) := by simp
        _ ≤ y := hK_le
    calc _ ≤ ∑ d ∈ prodP.divisors, |lambdaSquared w_sel d| := h1
      _ ≤ (∑ d1 ∈ prodP.divisors, |w_sel d1|) ^ 2 := (Finset.sum_le_sum h2).trans_eq h3
      _ ≤ y ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h4 2
      _ = w := Real.sq_sqrt (by linarith)
  -- Step 7: Combine via Mathlib's Selberg main inequality!
  have hsel := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s.toBoundingSieve)
    (lambdaSquared w_sel) (BoundingSieve.upperMoebius_lambdaSquared w_sel hw1)
  rw [hsifted_eq, hmain] at hsel
  have hmass_nn : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain_le : ((b - a : ℕ) : ℝ) * (1 / G) ≤ ((b - a : ℕ) : ℝ) / Real.log y := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hmass_nn hlog_pos hG_ge_log
  dsimp only [s] at hsel
  have hgoal : (((Finset.Ioc a b).filter (fun q => ∀ p ∈ P, ¬ p ∣ q)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) / Real.log y + w := by linarith
  convert hgoal

end OMA.P_mo_194285.Sel
end -- Erdos360_H1_part3a.lean

namespace OMA.P_mo_194285

open Finset Real

/-- the hypothesis of the statement for one set, one fixed exponent and fixed C, X -/
def Good (A : Set ℕ) (ε C X : ℝ) : Prop :=
  0 < C ∧ 2 ≤ X ∧
    ∀ x : ℝ, X ≤ x →
      (|((OMA.S_mo_194285.below A x).card : ℝ) - x / Real.sqrt (Real.log x)| ≤
        C * x ^ ((1 : ℝ) / 2 + ε)) ∧
      (∀ m a : ℕ, 0 < m → Nat.Coprime a m →
        |(((OMA.S_mo_194285.below A x).filter (fun n => n % m = a % m)).card : ℝ) -
          x / ((Nat.totient m : ℝ) * Real.sqrt (Real.log x))| ≤
            C * x ^ ((1 : ℝ) / 2 + ε))

/-- n is x-rough: positive and every prime factor p has p^8 > x -/
def Rough (x : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → x < (p : ℝ) ^ 8

open Classical in
lemma rough_count_aux {x : ℝ} (hx : 256 ≤ x) :
    (((range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)).card : ℝ) ≤
      8 * x / Real.log x + x ^ ((1 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hw : 4 ≤ x ^ ((1 : ℝ) / 4) := by
    have : (256 : ℝ) ^ ((1 : ℝ) / 4) = 4 := by
      rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    calc (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := this.symm
      _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) hx (by norm_num)
  have hsq : Real.sqrt (x ^ ((1 : ℝ) / 4)) = x ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have key := Sel.selberg_interval_upper (a := 0) (b := ⌊x⌋₊) (Nat.zero_le _) hw
  rw [hsq] at key
  have hlog8 : Real.log (x ^ ((1 : ℝ) / 8)) = Real.log x / 8 := by
    rw [Real.log_rpow hx0]; ring
  rw [hlog8] at key
  have hsub : ((range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)) ⊆
      ((Finset.Ioc 0 ⌊x⌋₊).filter (fun q => ∀ p ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 8)⌋₊).filter Nat.Prime, ¬ p ∣ q)) := by
    intro n hn
    obtain ⟨hnr, hR⟩ := mem_filter.1 hn
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨hR.1, Nat.lt_succ_iff.1 (mem_range.1 hnr)⟩, ?_⟩
    intro p hp hd
    obtain ⟨hpI, hpp⟩ := mem_filter.1 hp
    have hlt := hR.2 p hpp hd
    have hpf : (p : ℝ) ≤ x ^ ((1 : ℝ) / 8) := le_trans (by exact_mod_cast (mem_Icc.1 hpI).2)
      (Nat.floor_le (by positivity))
    have : (p : ℝ) ^ 8 ≤ (x ^ ((1 : ℝ) / 8)) ^ 8 := pow_le_pow_left₀ (by positivity) hpf 8
    have h8 : (x ^ ((1 : ℝ) / 8)) ^ 8 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have hc : (((range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)).card : ℝ) ≤ _ :=
    le_trans (by exact_mod_cast card_le_card hsub) key
  refine le_trans hc ?_
  have hfl : ((⌊x⌋₊ - 0 : ℕ) : ℝ) ≤ x := by simpa using Nat.floor_le hx0.le
  have : ((⌊x⌋₊ - 0 : ℕ) : ℝ) / (Real.log x / 8) ≤ 8 * x / Real.log x := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogx.le
  linarith

open Classical in
lemma rough_count : ∃ K X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    (((range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)).card : ℝ) ≤ K * x / Real.log x := by
  have e := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).bound one_pos
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 (e.and (Filter.eventually_ge_atTop (256 : ℝ)))
  refine ⟨9, X1, fun x hx => ?_⟩
  obtain ⟨hl, h256⟩ := hX1 x hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity), one_mul] at hl
  have h1 := rough_count_aux h256
  have h2 : x ^ ((1 : ℝ) / 4) ≤ x / Real.log x := by
    rw [le_div_iff₀ hlogx]
    have : x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc x ^ ((1 : ℝ) / 4) * Real.log x ≤ x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = x := this
  have : 9 * x / Real.log x = 8 * x / Real.log x + x / Real.log x := by ring
  linarith


lemma class_zero {A : Set ℕ} {ε C X x : ℝ} (hG : Good A ε C X) (hx : X ≤ x) {p : ℕ}
    (hp : p.Prime) :
    (((OMA.S_mo_194285.below A x).filter (fun n => n % p = 0)).card : ℝ) ≤
      p * (C * x ^ ((1 : ℝ) / 2 + ε)) := by
  set B := OMA.S_mo_194285.below A x
  set E := C * x ^ ((1 : ℝ) / 2 + ε)
  set L := Real.sqrt (Real.log x)
  obtain ⟨_, _, h⟩ := hG
  obtain ⟨h1, h2⟩ := h x hx
  have hfib : B.card = ∑ a ∈ range p, (B.filter (fun n => n % p = a)).card :=
    card_eq_sum_card_fiberwise (fun n _ => mem_range.2 (Nat.mod_lt _ hp.pos))
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
  rw [hp1, sum_range_succ'] at hfib
  rw [← hp1] at hfib
  have hlow : ∀ i ∈ range (p - 1),
      x / ((p - 1 : ℝ) * L) - E ≤ ((B.filter (fun n => n % p = i + 1)).card : ℝ) := by
    intro i hi
    have hi' : i + 1 < p := by rw [mem_range] at hi; omega
    have hcop : Nat.Coprime (i + 1) p :=
      (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2
        (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega))
    have := h2 p (i + 1) hp.pos hcop
    rw [Nat.mod_eq_of_lt hi', Nat.totient_prime hp] at this
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le]; simp
    rw [hc] at this
    have := (abs_le.1 this).1
    linarith
  have hsum := sum_le_sum hlow
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hfibR : (B.card : ℝ) = ∑ i ∈ range (p - 1), ((B.filter (fun n => n % p = i + 1)).card : ℝ)
      + ((B.filter (fun n => n % p = 0)).card : ℝ) := by
    rw [hfib]; push_cast; ring
  have hup := (abs_le.1 h1).2
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le]; simp
  rw [hc] at hsum
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hmain : ((p : ℝ) - 1) * (x / (((p : ℝ) - 1) * L)) = x / L := by
    by_cases hL : L = 0
    · simp [hL]
    · have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
  rw [mul_sub, hmain] at hsum
  nlinarith

open Classical in
lemma split (A : Set ℕ) (x : ℝ) :
    ((OMA.S_mo_194285.below A x).card : ℝ) ≤ 1 +
      ∑ p ∈ (range (⌊x ^ ((1 : ℝ) / 8)⌋₊ + 1)).filter Nat.Prime,
        (((OMA.S_mo_194285.below A x).filter (fun n => n % p = 0)).card : ℝ) +
      (((range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)).card : ℝ) := by
  set B := OMA.S_mo_194285.below A x
  set P := (range (⌊x ^ ((1 : ℝ) / 8)⌋₊ + 1)).filter Nat.Prime
  set R := (range (⌊x⌋₊ + 1)).filter (fun n => Rough x n)
  have hsub : B ⊆ ({0} ∪ P.biUnion (fun p => B.filter (fun n => n % p = 0))) ∪ R := by
    intro n hn
    have hnr : n ∈ range (⌊x⌋₊ + 1) := by
      simp only [B, OMA.S_mo_194285.below] at hn
      exact (mem_filter.1 hn).1
    by_cases h0 : n = 0
    · simp [h0]
    by_cases hR : Rough x n
    · exact mem_union_right _ (mem_filter.2 ⟨hnr, hR⟩)
    · apply mem_union_left
      apply mem_union_right
      have : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ^ 8 ≤ x := by
        by_contra hc
        push Not at hc
        exact hR ⟨Nat.one_le_iff_ne_zero.2 h0, fun p hp hd => hc p hp hd⟩
      obtain ⟨p, hp, hd, hle⟩ := this
      rw [mem_biUnion]
      refine ⟨p, ?_, mem_filter.2 ⟨hn, Nat.mod_eq_zero_of_dvd hd⟩⟩
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), hp⟩
      have h1 : ((p : ℝ) ^ 8) ^ ((8 : ℕ)⁻¹ : ℝ) = p :=
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
      have h2 : ((8 : ℕ)⁻¹ : ℝ) = (1 : ℝ) / 8 := by norm_num
      rw [← h1, h2]
      exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have hc := card_le_card hsub
  have hc2 : ((({0} ∪ P.biUnion (fun p => B.filter (fun n => n % p = 0))) ∪ R).card : ℝ) ≤
      1 + ∑ p ∈ P, ((B.filter (fun n => n % p = 0)).card : ℝ) + R.card := by
    have e1 := card_union_le ({0} ∪ P.biUnion (fun p => B.filter (fun n => n % p = 0))) R
    have e2 := card_union_le ({0} : Finset ℕ) (P.biUnion (fun p => B.filter (fun n => n % p = 0)))
    have e3 := card_biUnion_le (s := P) (t := fun p => B.filter (fun n => n % p = 0))
    have : ((({0} ∪ P.biUnion (fun p => B.filter (fun n => n % p = 0))) ∪ R).card : ℕ) ≤
        1 + ∑ p ∈ P, (B.filter (fun n => n % p = 0)).card + R.card := by
      simp only [card_singleton] at e2
      omega
    exact_mod_cast this
  exact le_trans (by exact_mod_cast hc) hc2

/-- the final asymptotic comparison -/
lemma asymp (D K M : ℝ) : ∃ x : ℝ, M ≤ x ∧ 1 ≤ x ∧
    D * x ^ ((7 : ℝ) / 8) + K * x / Real.log x < x / Real.sqrt (Real.log x) := by
  set c : ℝ := 1 / (2 * |D| + 1)
  have hc : 0 < c := by positivity
  have e4 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound hc
  have e3 := Real.tendsto_log_atTop.eventually_ge_atTop ((2 * |K| + 1) ^ 2 + 1)
  obtain ⟨x, hxM, hx1, hl, hlc⟩ :=
    ((Filter.eventually_ge_atTop M).and ((Filter.eventually_ge_atTop 1).and (e3.and e4))).exists
  refine ⟨x, hxM, hx1, ?_⟩
  set l := Real.log x
  set s := Real.sqrt l
  set y := x ^ ((1 : ℝ) / 8)
  set z := x ^ ((7 : ℝ) / 8)
  have hl0 : 0 ≤ l := by nlinarith [sq_nonneg (2 * |K| + 1)]
  have hy0 : 0 < y := by positivity
  have hz0 : 0 < z := by positivity
  have hzy : z * y = x := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hss : s * s = l := Real.mul_self_sqrt hl0
  have hs1 : 2 * |K| + 1 ≤ s := by
    rw [show s = Real.sqrt l from rfl]
    apply Real.le_sqrt_of_sq_le
    linarith
  have hs0 : 0 < s := by linarith [abs_nonneg K]
  have hsl : s ≤ l := by nlinarith [abs_nonneg K]
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg hy0.le] at hlc
  have hDs : 2 * |D| * s < y := by
    have h1 : 2 * |D| * s ≤ 2 * |D| * (c * y) := by
      have := abs_nonneg D
      nlinarith
    have h2 : 2 * |D| * (c * y) < y := by
      have : 2 * |D| * c < 1 := by
        simp only [c]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith
  have hA : D * z < x / (2 * s) := by
    rw [lt_div_iff₀ (by positivity), ← hzy]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity : (0 : ℝ) ≤ z * (2 * s)),
      mul_lt_mul_of_pos_left hDs hz0]
  have hB : K * x / l < x / (2 * s) := by
    have hx0 : 0 < x := by linarith
    rw [← hss, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hKs : 2 * |K| < s := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity : (0 : ℝ) ≤ x * (2 * s)),
      mul_lt_mul_of_pos_left hKs (by positivity : (0 : ℝ) < x * s)]
  have : x / s = x / (2 * s) + x / (2 * s) := by field_simp; ring
  rw [this]
  linarith

theorem disproof_body : ¬ (type_of% @OMA.S_mo_194285.main) := by
  rintro ⟨A, hA⟩
  obtain ⟨C, X, hC, hX, h⟩ := hA (1 / 8) (by norm_num)
  have hG : Good A (1 / 8) C X := ⟨hC, hX, h⟩
  obtain ⟨K, X0, hK⟩ := rough_count
  obtain ⟨x, hxM, hx1, hlt⟩ := asymp (1 + 3 * C) K (max X X0)
  have hxX : X ≤ x := le_trans (le_max_left _ _) hxM
  have hxX0 : X0 ≤ x := le_trans (le_max_right _ _) hxM
  have hsplit := split A x
  have hR := hK x hxX0
  set E := C * x ^ ((1 : ℝ) / 2 + 1 / 8)
  set N := ⌊x ^ ((1 : ℝ) / 8)⌋₊
  have hE0 : 0 ≤ E := by positivity
  have hsum : ∑ p ∈ (range (N + 1)).filter Nat.Prime,
      (((OMA.S_mo_194285.below A x).filter (fun n => n % p = 0)).card : ℝ) ≤
      ((N : ℝ) + 1) * (N * E) := by
    have : ∀ p ∈ (range (N + 1)).filter Nat.Prime,
        (((OMA.S_mo_194285.below A x).filter (fun n => n % p = 0)).card : ℝ) ≤ N * E := by
      intro p hp
      obtain ⟨hpr, hpp⟩ := mem_filter.1 hp
      have hpN : (p : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hpr)
      exact le_trans (class_zero hG hxX hpp) (mul_le_mul_of_nonneg_right hpN hE0)
    refine le_trans (sum_le_card_nsmul _ _ _ this) ?_
    rw [nsmul_eq_mul]
    have hc : (((range (N + 1)).filter Nat.Prime).card : ℝ) ≤ N + 1 := by
      have := card_filter_le (range (N + 1)) Nat.Prime
      rw [card_range] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hN : (N : ℝ) ≤ x ^ ((1 : ℝ) / 8) := Nat.floor_le (by positivity)
  have hy1 : 1 ≤ x ^ ((1 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
  have hlow := (abs_le.1 (h x hxX).1).1
  have e78 : x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 2 + 1 / 8) =
      x ^ ((7 : ℝ) / 8) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
  have h58 : x ^ ((1 : ℝ) / 2 + 1 / 8) ≤ x ^ ((7 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h1 : (1 : ℝ) ≤ x ^ ((7 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
  have hNE : ((N : ℝ) + 1) * (N * E) ≤ 2 * C * x ^ ((7 : ℝ) / 8) := by
    have a1 : ((N : ℝ) + 1) * N ≤ 2 * (x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 8)) := by
      have : (0 : ℝ) ≤ N := by positivity
      nlinarith
    calc ((N : ℝ) + 1) * (N * E) = (((N : ℝ) + 1) * N) * E := by ring
      _ ≤ 2 * (x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 8)) * E := mul_le_mul_of_nonneg_right a1 hE0
      _ = 2 * C * x ^ ((7 : ℝ) / 8) := by rw [← e78]; ring
  have hCE : E ≤ C * x ^ ((7 : ℝ) / 8) := mul_le_mul_of_nonneg_left h58 hC.le
  nlinarith

end OMA.P_mo_194285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194285.main) :=
  OMA.P_mo_194285.disproof_body
