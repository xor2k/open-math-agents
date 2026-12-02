import OMAReductions.R_oeis_a071824_R1
import Mathlib

/-! Finite range of the largest-prime-factor residue count. We compute the running counts of
integers whose largest prime factor is `1` resp. `3` mod `4`, checking in chunks that the
integer inequalities `(n - 2a)^2 > 4n`, `2a < n`, `(2b - n)^2 > 4n`, `n < 2b` hold. -/

namespace A071824
open OMA.S_oeis_a071824

def stp (m a b : ℕ) : ℕ × ℕ :=
  (a + if gpf m % 4 = 1 then 1 else 0, b + if gpf m % 4 = 3 then 1 else 0)

def good (n a b : ℕ) : Bool :=
  decide (2 * a < n ∧ 4 * n < (n - 2 * a) ^ 2 ∧ n < 2 * b ∧ 4 * n < (2 * b - n) ^ 2)

def run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool
  | 0, _, a, b => (a, b, true)
  | k + 1, m, a, b =>
    let r := run k (m + 1) (stp (m + 1) a b).1 (stp (m + 1) a b).2
    (r.1, r.2.1, (decide (m + 1 ≤ 1000) || good (m + 1) (stp (m + 1) a b).1 (stp (m + 1) a b).2) && r.2.2)

lemma aSeq_succ (n : ℕ) : aSeq (n + 1) = aSeq n + if gpf (n + 1) % 4 = 1 then 1 else 0 := by
  unfold aSeq
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext x; simp; omega, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma bSeq_succ (n : ℕ) : bSeq (n + 1) = bSeq n + if gpf (n + 1) % 4 = 3 then 1 else 0 := by
  unfold bSeq
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext x; simp; omega, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma run_spec : ∀ (k m a b a2 b2 : ℕ), run k m a b = (a2, b2, true) → aSeq m = a → bSeq m = b →
    (∀ n, m < n → n ≤ m + k → 1000 < n → good n (aSeq n) (bSeq n) = true) ∧
      aSeq (m + k) = a2 ∧ bSeq (m + k) = b2 := by
  intro k
  induction k with
  | zero =>
    intro m a b a2 b2 h ha hb
    simp only [run, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨fun n h1 h2 => by omega, ha, hb⟩
  | succ k ih =>
    intro m a b a2 b2 h ha hb
    have ha' : aSeq (m + 1) = (stp (m + 1) a b).1 := by rw [aSeq_succ, ha]; rfl
    have hb' : bSeq (m + 1) = (stp (m + 1) a b).2 := by rw [bSeq_succ, hb]; rfl
    generalize hr : run k (m + 1) (stp (m + 1) a b).1 (stp (m + 1) a b).2 = r at h
    obtain ⟨r1, r2, r3⟩ := r
    simp only [run, hr, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have h3' := Bool.and_eq_true_iff.mp h3
    have hr3 : r3 = true := h3'.2
    subst hr3
    have h4 := ih (m + 1) _ _ r1 r2 hr ha' hb'
    have h5 : (decide (m + 1 ≤ 1000) || good (m + 1) (stp (m + 1) a b).1 (stp (m + 1) a b).2) = true := by
      simpa using (Bool.and_eq_true_iff.mp h3).1
    refine ⟨fun n h1 h2 h6 => ?_, by rw [show m + (k + 1) = m + 1 + k by omega]; exact h4.2.1,
      by rw [show m + (k + 1) = m + 1 + k by omega]; exact h4.2.2⟩
    by_cases hn : n = m + 1
    · subst hn
      rw [ha', hb']
      simpa [h6.not_ge] using h5
    · exact h4.1 n (by omega) (by omega) h6

lemma good_real {n a b : ℕ} (h : good n a b = true) :
    (a : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧ (b : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ) := by
  simp only [good, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ((n - 2 * a : ℕ) : ℝ) = n - 2 * a := by push_cast [Nat.cast_sub h1.le]; ring
  have e2 : ((2 * b - n : ℕ) : ℝ) = 2 * b - n := by push_cast [Nat.cast_sub h3.le]; ring
  have f2 : (4 * n : ℝ) < ((n : ℝ) - 2 * a) ^ 2 := by rw [← e1]; exact_mod_cast h2
  have f4 : (4 * n : ℝ) < (2 * (b : ℝ) - n) ^ 2 := by rw [← e2]; exact_mod_cast h4
  have g1 : (2 * a : ℝ) < n := by exact_mod_cast h1
  have g3 : (n : ℝ) < 2 * b := by exact_mod_cast h3
  have s0 := Real.sqrt_nonneg (n : ℝ)
  have s1 := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  constructor
  · nlinarith
  · nlinarith

lemma chunk0 : run 500 0 0 0 = (220, 271, true) := by decide +kernel

lemma chunk1 : run 500 500 220 271 = (453, 537, true) := by decide +kernel

lemma chunk2 : run 500 1000 453 537 = (691, 798, true) := by decide +kernel

lemma chunk3 : run 500 1500 691 798 = (923, 1066, true) := by decide +kernel

lemma chunk4 : run 500 2000 923 1066 = (1168, 1320, true) := by decide +kernel

lemma chunk5 : run 500 2500 1168 1320 = (1403, 1585, true) := by decide +kernel

lemma chunk6 : run 500 3000 1403 1585 = (1644, 1844, true) := by decide +kernel

lemma chunk7 : run 500 3500 1644 1844 = (1877, 2111, true) := by decide +kernel

lemma chunk8 : run 500 4000 1877 2111 = (2120, 2367, true) := by decide +kernel

lemma chunk9 : run 500 4500 2120 2367 = (2362, 2625, true) := by decide +kernel

lemma chunk10 : run 500 5000 2362 2625 = (2596, 2891, true) := by decide +kernel

lemma chunk11 : run 500 5500 2596 2891 = (2839, 3148, true) := by decide +kernel

lemma chunk12 : run 500 6000 2839 3148 = (3082, 3405, true) := by decide +kernel

lemma chunk13 : run 500 6500 3082 3405 = (3321, 3666, true) := by decide +kernel

lemma chunk14 : run 500 7000 3321 3666 = (3565, 3922, true) := by decide +kernel

lemma chunk15 : run 500 7500 3565 3922 = (3800, 4187, true) := by decide +kernel

lemma chunk16 : run 500 8000 3800 4187 = (4049, 4437, true) := by decide +kernel

lemma chunk17 : run 500 8500 4049 4437 = (4289, 4697, true) := by decide +kernel

lemma chunk18 : run 500 9000 4289 4697 = (4531, 4955, true) := by decide +kernel

lemma chunk19 : run 500 9500 4531 4955 = (4772, 5214, true) := by decide +kernel

lemma all_good : ∀ n, 1000 < n → n ≤ 10000 → good n (aSeq n) (bSeq n) = true := by
  have s0 : aSeq 0 = 0 ∧ bSeq 0 = 0 := by decide +kernel
  have r0 := run_spec 500 0 _ _ _ _ chunk0 s0.1 s0.2
  have r1 := run_spec 500 500 _ _ _ _ chunk1 r0.2.1 r0.2.2
  have r2 := run_spec 500 1000 _ _ _ _ chunk2 r1.2.1 r1.2.2
  have r3 := run_spec 500 1500 _ _ _ _ chunk3 r2.2.1 r2.2.2
  have r4 := run_spec 500 2000 _ _ _ _ chunk4 r3.2.1 r3.2.2
  have r5 := run_spec 500 2500 _ _ _ _ chunk5 r4.2.1 r4.2.2
  have r6 := run_spec 500 3000 _ _ _ _ chunk6 r5.2.1 r5.2.2
  have r7 := run_spec 500 3500 _ _ _ _ chunk7 r6.2.1 r6.2.2
  have r8 := run_spec 500 4000 _ _ _ _ chunk8 r7.2.1 r7.2.2
  have r9 := run_spec 500 4500 _ _ _ _ chunk9 r8.2.1 r8.2.2
  have r10 := run_spec 500 5000 _ _ _ _ chunk10 r9.2.1 r9.2.2
  have r11 := run_spec 500 5500 _ _ _ _ chunk11 r10.2.1 r10.2.2
  have r12 := run_spec 500 6000 _ _ _ _ chunk12 r11.2.1 r11.2.2
  have r13 := run_spec 500 6500 _ _ _ _ chunk13 r12.2.1 r12.2.2
  have r14 := run_spec 500 7000 _ _ _ _ chunk14 r13.2.1 r13.2.2
  have r15 := run_spec 500 7500 _ _ _ _ chunk15 r14.2.1 r14.2.2
  have r16 := run_spec 500 8000 _ _ _ _ chunk16 r15.2.1 r15.2.2
  have r17 := run_spec 500 8500 _ _ _ _ chunk17 r16.2.1 r16.2.2
  have r18 := run_spec 500 9000 _ _ _ _ chunk18 r17.2.1 r17.2.2
  have r19 := run_spec 500 9500 _ _ _ _ chunk19 r18.2.1 r18.2.2
  intro n h1 h2
  by_cases c0 : n ≤ 500
  · exact r0.1 n (by omega) (by omega) h1
  by_cases c1 : n ≤ 1000
  · exact r1.1 n (by omega) (by omega) h1
  by_cases c2 : n ≤ 1500
  · exact r2.1 n (by omega) (by omega) h1
  by_cases c3 : n ≤ 2000
  · exact r3.1 n (by omega) (by omega) h1
  by_cases c4 : n ≤ 2500
  · exact r4.1 n (by omega) (by omega) h1
  by_cases c5 : n ≤ 3000
  · exact r5.1 n (by omega) (by omega) h1
  by_cases c6 : n ≤ 3500
  · exact r6.1 n (by omega) (by omega) h1
  by_cases c7 : n ≤ 4000
  · exact r7.1 n (by omega) (by omega) h1
  by_cases c8 : n ≤ 4500
  · exact r8.1 n (by omega) (by omega) h1
  by_cases c9 : n ≤ 5000
  · exact r9.1 n (by omega) (by omega) h1
  by_cases c10 : n ≤ 5500
  · exact r10.1 n (by omega) (by omega) h1
  by_cases c11 : n ≤ 6000
  · exact r11.1 n (by omega) (by omega) h1
  by_cases c12 : n ≤ 6500
  · exact r12.1 n (by omega) (by omega) h1
  by_cases c13 : n ≤ 7000
  · exact r13.1 n (by omega) (by omega) h1
  by_cases c14 : n ≤ 7500
  · exact r14.1 n (by omega) (by omega) h1
  by_cases c15 : n ≤ 8000
  · exact r15.1 n (by omega) (by omega) h1
  by_cases c16 : n ≤ 8500
  · exact r16.1 n (by omega) (by omega) h1
  by_cases c17 : n ≤ 9000
  · exact r17.1 n (by omega) (by omega) h1
  by_cases c18 : n ≤ 9500
  · exact r18.1 n (by omega) (by omega) h1
  by_cases c19 : n ≤ 10000
  · exact r19.1 n (by omega) (by omega) h1
  omega

end A071824

theorem OMA.solution : OMA.R_oeis_a071824_R1.H1 := by
  intro n h1 h2
  exact A071824.good_real (A071824.all_good n h1 h2)
