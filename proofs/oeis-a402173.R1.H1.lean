import OMAReductions.R_oeis_a402173_R1
import Mathlib

/-! The Euler product for the singular series.

For a prime `q ≥ 5` the four forms `r`, `r+2`, `2r+1`, `2r+3` vanish in exactly four residue
classes `0, q-2, (q-1)/2, (q-3)/2`, so the local factor is `(1-4/q)/(1-1/q)^4 = 1 + O(1/q^2)`.
The product of local factors therefore converges absolutely to a nonzero limit; all local
factors are positive, so the limit is positive. -/

namespace A402173

open OMA.S_oeis_a402173 Filter

lemma forbidden_eq (m : ℕ) (hm : 2 ≤ m) :
    forbiddenCount (2 * m + 1) = 4 := by
  have key : ∀ x k : ℕ, x < 3 * (2 * m + 1) → x % (2 * m + 1) = 0 → 0 < x →
      x = (2 * m + 1) ∨ x = 2 * (2 * m + 1) := by
    intro x k hx h0 hpos
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h0
    have : j < 3 := by nlinarith
    interval_cases j <;> omega
  have hset : (Finset.range (2 * m + 1)).filter (fun r =>
      r % (2 * m + 1) = 0 ∨ (r + 2) % (2 * m + 1) = 0 ∨
      (2 * r + 1) % (2 * m + 1) = 0 ∨ (2 * r + 3) % (2 * m + 1) = 0)
      = {0, 2 * m - 1, m, m - 1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, h | h | h | h⟩
      · left; rcases Nat.eq_zero_or_pos r with h0 | h0
        · exact h0
        · have := Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero h); omega
      · right; left
        have := key (r + 2) 0 (by omega) h (by omega); omega
      · right; right; left
        have := key (2 * r + 1) 0 (by omega) h (by omega); omega
      · right; right; right
        have := key (2 * r + 3) 0 (by omega) h (by omega); omega
    · rintro (h | h | h | h)
      · subst h; exact ⟨by omega, Or.inl (by simp)⟩
      · subst h
        refine ⟨by omega, Or.inr (Or.inl ?_)⟩
        have : 2 * m - 1 + 2 = 2 * m + 1 := by omega
        rw [this]; simp
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have : 2 * r + 1 = 2 * m + 1 := by omega
        rw [this]; simp
      · subst h
        refine ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have : 2 * (m - 1) + 3 = 2 * m + 1 := by omega
        rw [this]; simp
  unfold forbiddenCount
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega)]
  simp

lemma forbidden_prime (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) : forbiddenCount q = 4 := by
  rcases hq.eq_two_or_odd' with h | ⟨m, hm⟩
  · omega
  · rw [hm]; exact forbidden_eq m (by omega)

noncomputable def g (q : ℕ) : ℝ := (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

lemma fc2 : forbiddenCount 2 = 1 := by decide
lemma fc3 : forbiddenCount 3 = 2 := by decide

lemma g_pos (q : ℕ) (hq : q.Prime) : 0 < g q := by
  by_cases h5 : 5 ≤ q
  · have hq2 : (5 : ℝ) ≤ q := by exact_mod_cast h5
    have hden : 0 < (1 - 1 / (q : ℝ)) ^ 4 := by
      have : 0 < 1 - 1 / (q : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    unfold g
    apply div_pos _ hden
    rw [forbidden_prime q hq h5, sub_pos, div_lt_one (by linarith)]
    push_cast; linarith
  · have : q = 2 ∨ q = 3 := by
      have := hq.two_le
      have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
      omega
    rcases this with rfl | rfl
    · unfold g; rw [fc2]; norm_num
    · unfold g; rw [fc3]; norm_num

noncomputable def a (n : ℕ) : ℝ := if n.Prime then g n - 1 else 0

lemma a_bound (n : ℕ) : |a (n + 5)| ≤ 96 * (1 / ((n + 5 : ℕ) : ℝ) ^ 2) := by
  unfold a
  split_ifs with hp
  · unfold g
    rw [forbidden_prime _ hp (by omega)]
    set x : ℝ := ((n + 5 : ℕ) : ℝ) with hx
    have hx5 : 5 ≤ x := by rw [hx]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h1 : x - 1 ≠ 0 := by linarith
    have hxne : x ≠ 0 := by linarith
    have : (1 - ((4 : ℕ) : ℝ) / x) / (1 - 1 / x) ^ 4 - 1
        = (-6 * x ^ 2 + 4 * x - 1) / (x - 1) ^ 4 := by
      push_cast
      field_simp
      ring
    rw [this, abs_div, abs_of_pos (by positivity : (0:ℝ) < (x - 1) ^ 4)]
    rw [abs_of_neg (by nlinarith)]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : x ≤ 2 * (x - 1) := by linarith
    have h3 : x ^ 4 ≤ 16 * (x - 1) ^ 4 := by
      have := pow_le_pow_left₀ (by linarith) h2 4
      nlinarith
    nlinarith [sq_nonneg x, pow_pos (by linarith : (0:ℝ) < x) 2]
  · simp only [abs_zero]; positivity

lemma a_summable : Summable a := by
  rw [← summable_nat_add_iff 5]
  have : Summable (fun n : ℕ => 96 * (1 / ((n + 5 : ℕ) : ℝ) ^ 2)) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 5).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact Summable.of_norm_bounded this (fun n => by simpa using a_bound n)

lemma one_add_a (n : ℕ) : 1 + a n = if n.Prime then g n else 1 := by
  unfold a; split_ifs <;> ring

lemma partial_eq (N : ℕ) : partialConstant N = ∏ n ∈ Finset.range (N + 1), (1 + a n) := by
  unfold partialConstant
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) Nat.Prime]
  have : ∏ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), (1 + a n) = 1 := by
    apply Finset.prod_eq_one
    intro n hn
    rw [one_add_a, if_neg (Finset.mem_filter.mp hn).2]
  rw [this, mul_one]
  apply Finset.prod_congr rfl
  intro n hn
  rw [one_add_a, if_pos (Finset.mem_filter.mp hn).2]; rfl

end A402173

theorem OMA.solution : OMA.R_oeis_a402173_R1.H1 := by
  unfold OMA.R_oeis_a402173_R1.H1
  have hm : Multipliable (fun n => 1 + A402173.a n) :=
    Real.multipliable_one_add_of_summable A402173.a_summable
  have hne : ∏' n, (1 + A402173.a n) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro n
      rw [A402173.one_add_a]
      split_ifs with hp
      · exact (A402173.g_pos n hp).ne'
      · norm_num
    · exact A402173.a_summable.norm
  have hpos : ∀ N, 0 < OMA.S_oeis_a402173.partialConstant N := by
    intro N
    rw [A402173.partial_eq]
    apply Finset.prod_pos
    intro n _
    rw [A402173.one_add_a]
    split_ifs with hp
    · exact A402173.g_pos n hp
    · norm_num
  have ht := hm.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have ht' : Filter.Tendsto OMA.S_oeis_a402173.partialConstant Filter.atTop (nhds (∏' n, (1 + A402173.a n))) := by
    convert ht using 1
    funext N
    exact A402173.partial_eq N
  refine ⟨∏' n, (1 + A402173.a n), ?_, ht'⟩
  have hge : 0 ≤ ∏' n, (1 + A402173.a n) :=
    ge_of_tendsto' ht' (fun N => (hpos N).le)
  exact lt_of_le_of_ne hge (Ne.symm hne)
