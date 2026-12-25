import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1

/-
Proof of `Erdos145.erdos_145.R3.H2.R1.H1`:
Unconditional large prime-square witness bound for integer moments `m ≥ 2`
via pairwise disjoint squarefree-gap intervals, Chebyshev dyadic prime count
from `Nat.choose (2 * M) M ≤ 2 ^ (2 * M)`, and telescoping `∑ 1 / (k * (k + 1))`.
-/

-- Credit: @GusEllerm

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1

open Finset Erdos145
open scoped BigOperators Classical

private lemma prime_dvd_central_binom {M p : ℕ} (hp : p.Prime) (hlo : M < p) (hhi : p ≤ 2 * M) :
    p ∣ (2 * M).choose M := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
  have hsub : 2 * M - M = M := by omega
  rw [hsub] at hfac
  have hdvd : p ∣ (2 * M).factorial := hp.dvd_factorial.mpr hhi
  rw [← hfac] at hdvd
  have hnd : ¬ p ∣ M.factorial := by
    rw [hp.dvd_factorial]
    omega
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h1a | h1b
    · exact h1a
    · exact absurd h1b hnd
  · exact absurd h2 hnd

private lemma prod_primes_Ioc_le {M : ℕ} :
    ∏ p ∈ (Ioc M (2 * M)).filter Nat.Prime, p ≤ 2 ^ (2 * M) := by
  have hdvd : (∏ p ∈ (Ioc M (2 * M)).filter Nat.Prime, p) ∣ (2 * M).choose M := by
    refine Finset.prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) fun p hp => ?_
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    rw [mem_Ioc] at hmem
    exact prime_dvd_central_binom hpr hmem.1 hmem.2
  have hpos : 0 < (2 * M).choose M := Nat.choose_pos (by omega)
  have hle1 : ∏ p ∈ (Ioc M (2 * M)).filter Nat.Prime, p ≤ (2 * M).choose M :=
    Nat.le_of_dvd hpos hdvd
  have hle2 : (2 * M).choose M ≤ 2 ^ (2 * M) := by
    rw [← Nat.sum_range_choose (2 * M)]
    exact Finset.single_le_sum (f := fun k => (2 * M).choose k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  exact hle1.trans hle2

private lemma dyadic_prime_count {k : ℕ} (hk : 2 ≤ k) :
    k * ((Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ k := by
  set S := (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hsub : S ⊆ (Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    rw [mem_Ico] at hmem
    have hne : p ≠ 2 ^ k := by
      intro heq
      have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      rw [← heq] at h2
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2).symm
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ (2 * 2 ^ k) :=
    (Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      (mem_filter.mp hp).2.one_le).trans prod_primes_Ioc_le
  have hpow_le : (2 ^ k) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ k) ^ S.card
        = ∏ _p ∈ S, 2 ^ k := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
  have h2le : 2 ^ (k * S.card) ≤ 2 ^ (2 * 2 ^ k) := by
    rw [pow_mul]
    exact hpow_le.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2le

private lemma dyadic_shell_sum_le {k : ℕ} (hk : 2 ≤ k) :
    ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤
      2 * ((1 : ℝ) / k - 1 / (k + 1 : ℝ)) := by
  set S := (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hlog : ∀ p ∈ S, Nat.log 2 p = k := by
    intro p hp
    have hmem := mem_Ico.mp (mem_filter.mp hp).1
    exact Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨hmem.1, hmem.2⟩
  have hterm : ∀ p ∈ S,
      (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤
        (1 : ℝ) / ((2 ^ k : ℝ) * ((k : ℝ) + 1)) := by
    intro p hp
    rw [hlog p hp]
    have hmem := mem_Ico.mp (mem_filter.mp hp).1
    have hp_ge : (2 ^ k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmem.1
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le (mul_pos h2k_pos hk1_pos)
      (mul_le_mul_of_nonneg_right hp_ge hk1_pos.le)
  have hsum : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤
      (S.card : ℝ) / ((2 ^ k : ℝ) * ((k : ℝ) + 1)) := by
    calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))
        ≤ ∑ _p ∈ S, (1 : ℝ) / ((2 ^ k : ℝ) * ((k : ℝ) + 1)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) / ((2 ^ k : ℝ) * ((k : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcnt : (k : ℝ) * (S.card : ℝ) ≤ 2 * (2 ^ k : ℝ) := by
    exact_mod_cast dyadic_prime_count hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hS_le : (S.card : ℝ) ≤ 2 * (2 ^ k : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
  refine hsum.trans ?_
  calc (S.card : ℝ) / ((2 ^ k : ℝ) * ((k : ℝ) + 1))
      ≤ (2 * (2 ^ k : ℝ) / (k : ℝ)) / ((2 ^ k : ℝ) * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hS_le (mul_pos h2k_pos hk1_pos).le
    _ = 2 * ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne', h2k_pos.ne']
        ring

private lemma telescope_sum_le (K : ℕ) :
    ∑ k ∈ Ico 2 (K + 2), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤ 1 / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Ico 2 (K + 1 + 2) = insert (K + 2) (Ico 2 (K + 2)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hnotmem : K + 2 ∉ Ico 2 (K + 2) := by simp
    have htele : ∀ m : ℕ, ∑ k ∈ Ico 2 (m + 2), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        (1 : ℝ) / 2 - 1 / ((m + 2 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        have hs : Ico 2 (m + 1 + 2) = insert (m + 2) (Ico 2 (m + 2)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ihm]
        push_cast
        ring
    rw [htele (K + 1)]
    have hpos : (0 : ℝ) ≤ 1 / (((K + 1 + 2 : ℕ) : ℝ)) := by positivity
    linarith

private lemma prime_recip_log_sum_le (N : ℕ) :
    ∑ p ∈ (Icc 2 N).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤ 8 := by
  let K := Nat.log 2 (max N 2)
  have hsub : (Icc 2 N).filter Nat.Prime ⊆
      (Ico 1 (K + 2)).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    rw [mem_Icc] at hmem
    rw [mem_biUnion]
    refine ⟨Nat.log 2 p, ?_, ?_⟩
    · rw [mem_Ico]
      have h1 : 1 ≤ Nat.log 2 p := by
        rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
        simpa using hmem.1
      have h2 : Nat.log 2 p ≤ K := Nat.log_mono_right (le_trans hmem.2 (le_max_left N 2))
      omega
    · rw [mem_filter, mem_Ico]
      exact ⟨⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) p⟩, hpr⟩
  have hnn : ∀ p : ℕ, 0 ≤ (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) := fun _ => by positivity
  have h1 : ∑ p ∈ (Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤
      ∑ k ∈ Ico 1 (K + 2), ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) := by
    calc ∑ p ∈ (Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))
        ≤ ∑ p ∈ (Ico 1 (K + 2)).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
            (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
      _ = ∑ k ∈ Ico 1 (K + 2), ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) := by
          refine Finset.sum_biUnion ?_
          intro k₁ hk₁ k₂ hk₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          have h1 := mem_Ico.mp (mem_filter.mp hp₁).1
          have h2 := mem_Ico.mp (mem_filter.mp hp₂).1
          have hl1 : Nat.log 2 p = k₁ :=
            (Nat.log_eq_iff (Or.inr ⟨by decide, by have := Nat.one_le_two_pow (n := k₁); omega⟩)).mpr h1
          have hl2 : Nat.log 2 p = k₂ :=
            (Nat.log_eq_iff (Or.inr ⟨by decide, by have := Nat.one_le_two_pow (n := k₂); omega⟩)).mpr h2
          exact hne (hl1.symm.trans hl2)
  have hsplit : Ico 1 (K + 2) = insert 1 (Ico 2 (K + 2)) := by
    ext x; simp only [mem_Ico, mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at h1
  have hk1 : ∑ p ∈ (Ico (2 ^ 1) (2 ^ 2)).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤ 2 := by
    have hset : (Ico (2 ^ 1) (2 ^ 2)).filter Nat.Prime = {2, 3} := by decide
    rw [hset, Finset.sum_pair (by decide)]
    have hl2 : Nat.log 2 2 = 1 := by decide
    have hl3 : Nat.log 2 3 = 1 := by decide
    rw [hl2, hl3]
    norm_num
  have hge2 : ∑ k ∈ Ico 2 (K + 2), ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤ 1 := by
    calc ∑ k ∈ Ico 2 (K + 2), ∑ p ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
            (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))
        ≤ ∑ k ∈ Ico 2 (K + 2), 2 * ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum fun k hk => dyadic_shell_sum_le (mem_Ico.mp hk).1
      _ = 2 * ∑ k ∈ Ico 2 (K + 2), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
          (Finset.mul_sum ..).symm
      _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (telescope_sum_le K) (by norm_num)
      _ = 1 := by norm_num
  linarith

end OMA.R_Erdos145_erdos_145_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1.H1 := by
  classical
  open Finset Erdos145 in
  intro m hm y hy
  set S := ((A y).filter (fun n => s (n + 1) ≤ ⌊y⌋₊)).filter (fun n =>
    ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p)
  have hs_mono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
  let P_all := (Icc 2 ⌊y⌋₊).filter Nat.Prime
  let wp : ℕ → ℕ := fun n =>
    if h : ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
    then h.choose else 0
  let wq : ℕ → ℕ := fun n =>
    if h : ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
    then h.choose_spec.choose else 0
  have hspec : ∀ n ∈ S,
      (wp n).Prime ∧ s n < (wp n) ^ 2 * wq n ∧ (wp n) ^ 2 * wq n < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 (wp n) + 1) ≤ wp n ∧
      s (n + 1) ≤ ⌊y⌋₊ := by
    intro n hn
    obtain ⟨hn1, hEx⟩ := mem_filter.mp hn
    obtain ⟨_, hle⟩ := mem_filter.mp hn1
    have hwp : wp n = hEx.choose := dif_pos hEx
    have hwq : wq n = hEx.choose_spec.choose := dif_pos hEx
    rw [hwp, hwq]
    obtain ⟨hp, h1, h2, h3⟩ := hEx.choose_spec.choose_spec
    exact ⟨hp, h1, h2, h3, hle⟩
  have hmaps : ∀ n ∈ S, wp n ∈ P_all := by
    intro n hn
    obtain ⟨hp, h1, h2, _, hle⟩ := hspec n hn
    have hq_pos : 0 < wq n := by
      by_contra hq0
      have : wq n = 0 := by omega
      rw [this, mul_zero] at h1
      omega
    have hp_le : wp n ≤ ⌊y⌋₊ := by
      have : wp n ≤ (wp n) ^ 2 * wq n := by
        calc wp n ≤ (wp n) * (wp n) := Nat.le_mul_self _
          _ = (wp n) ^ 2 := (sq _).symm
          _ ≤ (wp n) ^ 2 * wq n := Nat.le_mul_of_pos_right _ hq_pos
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩
  change ∑ n ∈ S, ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤ 8 * y
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ P_all,
      ∑ n ∈ S.filter (fun n => wp n = p), ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤
        y * ((1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) := by
    intro p hp_mem
    have hp : p.Prime := (mem_filter.mp hp_mem).2
    have hcard : (S.filter (fun n => wp n = p)).card ≤ ⌊y⌋₊ / p ^ 2 := by
      have hmaps_q : Set.MapsTo wq ↑(S.filter (fun n => wp n = p)) ↑(Icc 1 (⌊y⌋₊ / p ^ 2)) := by
        intro n hn
        obtain ⟨hnS, hwp⟩ := mem_filter.mp (Finset.mem_coe.mp hn)
        obtain ⟨_, h1, h2, _, hle⟩ := hspec n hnS
        rw [hwp] at h1 h2
        have hq_pos : 1 ≤ wq n := by
          by_contra hq0
          have : wq n = 0 := by omega
          rw [this, mul_zero] at h1
          omega
        have hq_le : wq n ≤ ⌊y⌋₊ / p ^ 2 := by
          rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 2)]
          rw [mul_comm]
          omega
        exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨hq_pos, hq_le⟩)
      have hinj_q : Set.InjOn wq ↑(S.filter (fun n => wp n = p)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨hn₁S, hwp₁⟩ := mem_filter.mp (Finset.mem_coe.mp hn₁)
        obtain ⟨hn₂S, hwp₂⟩ := mem_filter.mp (Finset.mem_coe.mp hn₂)
        obtain ⟨_, h1a, h2a, _, _⟩ := hspec n₁ hn₁S
        obtain ⟨_, h1b, h2b, _, _⟩ := hspec n₂ hn₂S
        rw [hwp₁] at h1a h2a
        rw [hwp₂] at h1b h2b
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsle : s (n₁ + 1) ≤ s n₂ := hs_mono.monotone (by omega)
          rw [heq] at h2a
          omega
        · have hsle : s (n₂ + 1) ≤ s n₁ := hs_mono.monotone (by omega)
          rw [heq] at h1a
          omega
      calc (S.filter (fun n => wp n = p)).card
          ≤ (Icc 1 (⌊y⌋₊ / p ^ 2)).card := Finset.card_le_card_of_injOn wq hmaps_q hinj_q
        _ = ⌊y⌋₊ / p ^ 2 := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (⌊y⌋₊ / p ^ 2) 1
    have hterm_le : ∀ n ∈ S.filter (fun n => wp n = p),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤ (p : ℝ) / ((Nat.log 2 p : ℝ) + 1) := by
      intro n hn
      obtain ⟨hnS, hwp⟩ := mem_filter.mp hn
      obtain ⟨_, _, _, h3, _⟩ := hspec n hnS
      rw [hwp] at h3
      have h3r : ((s (n + 1) - s n : ℕ) : ℝ) ^ m * ((Nat.log 2 p : ℝ) + 1) ≤ (p : ℝ) := by
        exact_mod_cast h3
      have hpos : (0 : ℝ) < (Nat.log 2 p : ℝ) + 1 := by positivity
      exact (le_div_iff₀ hpos).mpr h3r
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcard_r : ((S.filter (fun n => wp n = p)).card : ℝ) ≤ y / (p : ℝ) ^ 2 := by
      have h1 : ((S.filter (fun n => wp n = p)).card : ℝ) * (p : ℝ) ^ 2 ≤ (⌊y⌋₊ : ℝ) := by
        have hnat : (S.filter (fun n => wp n = p)).card * p ^ 2 ≤ ⌊y⌋₊ :=
          (Nat.mul_le_mul_right (p ^ 2) hcard).trans (Nat.div_mul_le_self ⌊y⌋₊ (p ^ 2))
        exact_mod_cast hnat
      have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
      exact (le_div_iff₀ (pow_pos hp_pos 2)).mpr (h1.trans h2)
    have hlog_pos : (0 : ℝ) < (Nat.log 2 p : ℝ) + 1 := by positivity
    calc ∑ n ∈ S.filter (fun n => wp n = p), ((s (n + 1) - s n : ℕ) : ℝ) ^ m
        ≤ ∑ _n ∈ S.filter (fun n => wp n = p), (p : ℝ) / ((Nat.log 2 p : ℝ) + 1) :=
          Finset.sum_le_sum hterm_le
      _ = ((S.filter (fun n => wp n = p)).card : ℝ) * ((p : ℝ) / ((Nat.log 2 p : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (y / (p : ℝ) ^ 2) * ((p : ℝ) / ((Nat.log 2 p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_r (div_pos hp_pos hlog_pos).le
      _ = y * ((1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) := by
          field_simp [hp_pos.ne', hlog_pos.ne']
  calc ∑ p ∈ P_all, ∑ n ∈ S.filter (fun n => wp n = p), ((s (n + 1) - s n : ℕ) : ℝ) ^ m
      ≤ ∑ p ∈ P_all, y * ((1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) :=
        Finset.sum_le_sum hfiber
    _ = y * ∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) :=
        (Finset.mul_sum ..).symm
    _ ≤ y * 8 := mul_le_mul_of_nonneg_left
        (OMA.R_Erdos145_erdos_145_R3_H2_R1.prime_recip_log_sum_le ⌊y⌋₊) hy
    _ = 8 * y := mul_comm y 8
