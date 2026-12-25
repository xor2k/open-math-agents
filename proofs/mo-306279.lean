import OMAStatements.S_mo_306279
import Mathlib

namespace OMA.P_mo_306279

open OMA.S_mo_306279

lemma invS_succ (d : ℕ → ℚ) (n : ℕ) :
    invS d (n + 1) = -∑ i ∈ Finset.range (n + 1), invS d i * d (n + 1 - i) := by
  rw [invS, Fin.sum_univ_eq_sum_range (fun i => invS d i * d (n + 1 - i))]

lemma mulCoeff_invS (d : ℕ → ℚ) (hd0 : d 0 = 1) (k : ℕ) :
    mulCoeff (invS d) d k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [mulCoeff, invS, hd0]
  | succ n =>
    simp only [mulCoeff, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_range_succ, Nat.sub_self, hd0, mul_one, invS_succ]
    ring

lemma tdS_vals : tdS 0 = 1 ∧ tdS 1 = 1 / 2 ∧ tdS 2 = 1 / 12 ∧ tdS 3 = 0 ∧
    tdS 4 = -1 / 720 ∧ tdS 5 = 0 ∧ tdS 6 = 1 / 30240 ∧ tdS 7 = 0 ∧ tdS 8 = -1 / 1209600 := by
  have h0 : invS tdDen 0 = 1 := by simp [invS]
  have h1 : invS tdDen 1 = 1 / 2 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0]; norm_num
  have h2 : invS tdDen 2 = 1 / 12 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1]; norm_num
  have h3 : invS tdDen 3 = 0 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2]; norm_num
  have h4 : invS tdDen 4 = -1 / 720 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3]; norm_num
  have h5 : invS tdDen 5 = 0 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4]; norm_num
  have h6 : invS tdDen 6 = 1 / 30240 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5]; norm_num
  have h7 : invS tdDen 7 = 0 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6]; norm_num
  have h8 : invS tdDen 8 = -1 / 1209600 := by
    simp [invS_succ, tdDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma ahatS_vals : ahatS 0 = 1 ∧ ahatS 1 = 0 ∧ ahatS 2 = -1 / 24 ∧ ahatS 3 = 0 ∧
    ahatS 4 = 7 / 5760 ∧ ahatS 5 = 0 ∧ ahatS 6 = -31 / 967680 ∧ ahatS 7 = 0 ∧ ahatS 8 = 127 / 154828800 := by
  have h0 : invS ahatDen 0 = 1 := by simp [invS]
  have h1 : invS ahatDen 1 = 0 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0]
  have h2 : invS ahatDen 2 = -1 / 24 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1]; norm_num
  have h3 : invS ahatDen 3 = 0 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2]
  have h4 : invS ahatDen 4 = 7 / 5760 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3]; norm_num
  have h5 : invS ahatDen 5 = 0 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4]
  have h6 : invS ahatDen 6 = -31 / 967680 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5]; norm_num
  have h7 : invS ahatDen 7 = 0 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6]
  have h8 : invS ahatDen 8 = 127 / 154828800 := by
    simp [invS_succ, ahatDen, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma invSinh_vals : let s := invS sinhOverX
    s 0 = 1 ∧ s 1 = 0 ∧ s 2 = -1 / 6 ∧ s 3 = 0 ∧
    s 4 = 7 / 360 ∧ s 5 = 0 ∧ s 6 = -31 / 15120 ∧ s 7 = 0 ∧ s 8 = 127 / 604800 := by
  dsimp only
  have h0 : invS sinhOverX 0 = 1 := by simp [invS]
  have h1 : invS sinhOverX 1 = 0 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0]
  have h2 : invS sinhOverX 2 = -1 / 6 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1]; norm_num
  have h3 : invS sinhOverX 3 = 0 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2]
  have h4 : invS sinhOverX 4 = 7 / 360 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3]; norm_num
  have h5 : invS sinhOverX 5 = 0 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4]
  have h6 : invS sinhOverX 6 = -31 / 15120 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5]; norm_num
  have h7 : invS sinhOverX 7 = 0 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6]
  have h8 : invS sinhOverX 8 = 127 / 604800 := by
    simp [invS_succ, sinhOverX, Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

lemma lS_vals : lS 0 = 1 ∧ lS 1 = 0 ∧ lS 2 = 1 / 3 ∧ lS 3 = 0 ∧
    lS 4 = -1 / 45 ∧ lS 5 = 0 ∧ lS 6 = 2 / 945 ∧ lS 7 = 0 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, _⟩ := invSinh_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [lS, mulCoeff, coshS, Finset.sum_range_succ, Nat.factorial, s0, s1, s2, s3, s4, s5, s6, s7]; try norm_num)

end OMA.P_mo_306279

open OMA.P_mo_306279 OMA.S_mo_306279 in
theorem OMA.solution : type_of% @OMA.S_mo_306279.main := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := tdS_vals
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ahatS_vals
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := invSinh_vals
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := lS_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _; exact mulCoeff_invS tdDen (by simp [tdDen]) k
  · intro k _; exact mulCoeff_invS ahatDen (by simp [ahatDen]) k
  · intro k hk
    have hmul : ∀ a b c : ℕ → ℚ, mulCoeff (mulCoeff a b) c k = mulCoeff a (mulCoeff b c) k := by
      intro a b c
      simp only [mulCoeff, Finset.sum_mul, Finset.mul_sum]
      calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), a j * b (i - j) * c (k - i)
          = ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k - j + 1), a j * (b m * c (k - j - m)) := by
              have hL : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), a j * b (i - j) * c (k - i)) =
                  ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.2 ≤ p.1),
                    a p.2 * b (p.1 - p.2) * c (k - p.1) := by
                rw [Finset.sum_filter, Finset.sum_product]
                apply Finset.sum_congr rfl; intro i hi
                rw [← Finset.sum_filter]
                have hset : (Finset.range (k + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
                rw [hset]
              have hR : (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k - j + 1), a j * (b m * c (k - j - m))) =
                  ∑ q ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun q => q.1 + q.2 ≤ k),
                    a q.1 * (b q.2 * c (k - q.1 - q.2)) := by
                rw [Finset.sum_filter, Finset.sum_product]
                apply Finset.sum_congr rfl; intro j hj
                rw [← Finset.sum_filter]
                have hset : (Finset.range (k + 1)).filter (fun m => j + m ≤ k) = Finset.range (k - j + 1) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
                rw [hset]
              rw [hL, hR]
              apply Finset.sum_bij (fun p _ => (p.2, p.1 - p.2))
              · intro ⟨i, j⟩ hp
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
                omega
              · intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 heq
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext (by omega) heq.1
              · intro ⟨j, m⟩ hq
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
                refine ⟨(j + m, j), ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
                · simp only [Prod.mk.injEq, true_and]; omega
              · intro ⟨i, j⟩ hp
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                have : k - j - (i - j) = k - i := by omega
                rw [this, mul_assoc]
        _ = _ := by rfl
    change mulCoeff (mulCoeff coshS (invS sinhOverX)) sinhOverX k = coshS k
    rw [hmul]
    simp only [mulCoeff]
    have hinv : ∀ m : ℕ, mulCoeff (invS sinhOverX) sinhOverX m = if m = 0 then 1 else 0 :=
      mulCoeff_invS sinhOverX (by simp [sinhOverX])
    simp only [mulCoeff] at hinv
    simp_rw [hinv]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      have : k - i ≠ 0 := by omega
      simp [this]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  · intro k hk
    interval_cases k <;>
      (simp [mulCoeff, expS, Finset.sum_range_succ, Nat.factorial,
        t0, t1, t2, t3, t4, t5, t6, t7, t8, a0, a1, a2, a3, a4, a5, a6, a7, a8]; try norm_num)
  · intro k hk hodd
    interval_cases k <;> simp_all
  · exact ⟨t0, t1, t2, t3, t4, t5, t6⟩
  · exact ⟨a0, a2, a4, a6⟩
  · exact ⟨l0, l2, l4, l6⟩
  · intro x y; dsimp only
    simp [prod2, Finset.sum_range_succ, t0, t1, t2, a0, a1, a2]; constructor <;> [ring; constructor <;> ring]
  · intro x y z; dsimp only
    constructor
    · simp [prod3, prod2, Finset.sum_range_succ, t0, t1, t2, t3]; ring
    · intro hc1
      have hz : z = -x - y := by linarith
      subst hz
      constructor
      · simp [prod3, prod2, Finset.sum_range_succ, t0, t1, t2, a0, a1, a2]; ring
      · simp [prod3, prod2, Finset.sum_range_succ, t0, t1, t2, t3, a0, a1, a2, a3]; ring
  · intro w x y z; dsimp only; intro hc1
    have hz : z = -w - x - y := by linarith
    subst hz
    refine ⟨by ring, by ring, ?_, ?_, ?_⟩
    · simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, t0, t1, t2, t3, t4]; ring
    · simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, a0, a1, a2, a3, a4]; ring
    · simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, t0, t1, t2, t3, t4, a0, a1, a2, a3, a4]; ring
  · intro w x y z; dsimp only
    refine ⟨by simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2]; ring,
            by simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2, l3, l4]; ring,
            by simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2, a0, a1, a2]; ring,
            1, 0, 0, 0, ?_⟩
    simp only [prod4, prod3, prod2, Finset.sum_range_succ, Finset.sum_range_zero, l0, l1, l2, l3, l4, a0, a1, a2, a3, a4]
    norm_num
