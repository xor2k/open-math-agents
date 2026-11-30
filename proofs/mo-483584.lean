import OMAStatements.S_mo_483584
import Mathlib


namespace OMA.P_mo_483584
open OMA.S_mo_483584

theorem conv (A B c l u t : ℝ) (hA : c ≤ A ^ 2) (hl : (A * l - B) ^ 2 ≤ c * (1 + l ^ 2))
    (hu : (A * u - B) ^ 2 ≤ c * (1 + u ^ 2)) (hlt : l ≤ t) (htu : t ≤ u) :
    (A * t - B) ^ 2 ≤ c * (1 + t ^ 2) := by
  rcases eq_or_lt_of_le (hlt.trans htu) with heq | hlu
  · have : t = l := by linarith
    subst this; exact hl
  · have key : (u - l) * ((A * t - B) ^ 2 - c * (1 + t ^ 2)) =
        (u - t) * ((A * l - B) ^ 2 - c * (1 + l ^ 2)) + (t - l) * ((A * u - B) ^ 2 - c * (1 + u ^ 2))
        - (A ^ 2 - c) * (t - l) * (u - t) * (u - l) := by ring
    have h1 : (u - t) * ((A * l - B) ^ 2 - c * (1 + l ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : (t - l) * ((A * u - B) ^ 2 - c * (1 + u ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h3 : 0 ≤ (A ^ 2 - c) * (t - l) * (u - t) * (u - l) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      linarith
    have h4 : (u - l) * ((A * t - B) ^ 2 - c * (1 + t ^ 2)) ≤ 0 := by linarith
    have h5 : (A * t - B) ^ 2 - c * (1 + t ^ 2) ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (sub_pos.mpr hlu) hc
      linarith
    linarith

theorem piece (R r t : ℝ) (a b : ℕ) (c l u : ℝ) (htree : tree a b)
    (hn : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2) (hc : c ≤ r ^ 2) (hA : c ≤ (a : ℝ) ^ 2)
    (hl : ((a : ℝ) * l - b) ^ 2 ≤ c * (1 + l ^ 2)) (hu : ((a : ℝ) * u - b) ^ 2 ≤ c * (1 + u ^ 2))
    (hlt : l ≤ t) (htu : t ≤ u) :
    ∃ a b : ℕ, tree a b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2 ∧
      ((a : ℝ) * t - b) ^ 2 ≤ r ^ 2 * (1 + t ^ 2) := by
  refine ⟨a, b, htree, hn, ?_⟩
  have h1 := conv a b c l u t hA hl hu hlt htu
  have h2 : c * (1 + t ^ 2) ≤ r ^ 2 * (1 + t ^ 2) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

theorem tree_norm (a b : ℕ) (h : tree a b) : 2 ≤ a ^ 2 + b ^ 2 := by
  rcases h with ⟨_, h | ⟨rfl, hp, _⟩⟩
  · exact h.two_le
  · have := hp.two_le; nlinarith

theorem not_three (a b : ℕ) (h : tree a b) : a ≠ 3 * b := by
  rintro rfl
  rcases h with ⟨_, h | ⟨rfl, hp, _⟩⟩
  · have e : (3 * b) ^ 2 + b ^ 2 = 2 * (5 * b ^ 2) := by ring
    rw [e, Nat.prime_mul_iff] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · have : b ^ 2 ≤ 0 := by omega
      have : b = 0 := by nlinarith
      subst this; simp at h
    · omega
  · exact Nat.not_prime_zero (by simpa using hp)

theorem bound_a (R : ℝ) (a b : ℕ) (N : ℕ) (hn : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2)
    (hR : R ^ 2 < ((N : ℝ) + 1) ^ 2) : a ≤ N := by
  have h1 : (a : ℝ) ^ 2 < ((N : ℝ) + 1) ^ 2 := by
    have := sq_nonneg (b : ℝ); linarith
  have h2 : (a : ℝ) < (N : ℝ) + 1 := by
    by_contra hc
    push Not at hc
    have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    nlinarith
  have h3 : (a : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; exact h2
  have := Nat.cast_lt.mp h3
  omega

end OMA.P_mo_483584

open OMA.S_mo_483584 OMA.P_mo_483584 in
theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r hR hr
  have t11 : tree 1 1 := by unfold tree; norm_num
  have t21 : tree 2 1 := by unfold tree; norm_num
  have t30 : tree 3 0 := by unfold tree; norm_num
  have t41 : tree 4 1 := by unfold tree; norm_num
  have t61 : tree 6 1 := by unfold tree; norm_num
  have t101 : tree 10 1 := by unfold tree; norm_num
  constructor
  · intro hb
    have h2 : 2 ≤ R ^ 2 := by
      obtain ⟨a, b, ht, hn, _⟩ := hb 0 le_rfl zero_le_one
      have := tree_norm a b ht
      have : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast this
      linarith
    refine ⟨h2, ?_⟩
    unfold criticalSq
    split_ifs with s9 s17 s37 s101
    · obtain ⟨a, b, ht, hn, hi⟩ := hb 0 le_rfl zero_le_one
      have ha := bound_a R a b 2 hn (by norm_num; linarith)
      have hba := ht.1
      interval_cases a <;> interval_cases b <;> (try norm_num [tree] at ht) <;> (try norm_num at hn) <;>
        (try norm_num at hi) <;> (try norm_num) <;> linarith
    · obtain ⟨a, b, ht, hn, hi⟩ := hb (1/5) (by norm_num) (by norm_num)
      have ha := bound_a R a b 4 hn (by norm_num; linarith)
      have hba := ht.1
      interval_cases a <;> interval_cases b <;> (try norm_num [tree] at ht) <;> (try norm_num at hn) <;>
        (try norm_num at hi) <;> (try norm_num) <;> linarith
    · obtain ⟨a, b, ht, hn, hi⟩ := hb (1/7) (by norm_num) (by norm_num)
      have ha := bound_a R a b 6 hn (by norm_num; linarith)
      have hba := ht.1
      interval_cases a <;> interval_cases b <;> (try norm_num [tree] at ht) <;> (try norm_num at hn) <;>
        (try norm_num at hi) <;> (try norm_num) <;> linarith
    · obtain ⟨a, b, ht, hn, hi⟩ := hb (1/9) (by norm_num) (by norm_num)
      have ha := bound_a R a b 10 hn (by norm_num; linarith)
      have hba := ht.1
      interval_cases a <;> interval_cases b <;> (try norm_num [tree] at ht) <;> (try norm_num at hn) <;>
        (try norm_num at hi) <;> (try norm_num) <;> linarith
    · obtain ⟨a, b, ht, hn, hi⟩ := hb (1/3) (by norm_num) (by norm_num)
      have hne := not_three a b ht
      have hz : ((a : ℤ) - 3 * b) ≠ 0 := by omega
      have h1 : (1 : ℝ) ≤ ((a : ℝ) - 3 * b) ^ 2 := by
        have : (1 : ℤ) ≤ ((a : ℤ) - 3 * b) ^ 2 := by
          have := sq_pos_of_ne_zero hz
          omega
        exact_mod_cast this
      nlinarith
  · rintro ⟨h2, hc⟩ t ht0 ht1
    unfold criticalSq at hc
    split_ifs at hc with s9 s17 s37 s101
    · exact piece R r t 1 1 1 0 1 t11 (by norm_num; linarith) hc (by norm_num) (by norm_num)
        (by norm_num) ht0 ht1
    · push Not at s9
      by_cases h1 : t ≤ 1/5
      · exact piece R r t 3 0 (9/26) 0 (1/5) t30 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) ht0 h1
      by_cases h2' : t ≤ 4/5
      · exact piece R r t 2 1 (9/26) (1/5) (4/5) t21 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h2'
      · exact piece R r t 1 1 (9/26) (4/5) 1 t11 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) ht1
    · push Not at s9 s17
      by_cases h1 : t ≤ 1/7
      · exact piece R r t 3 0 (9/50) 0 (1/7) t30 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) ht0 h1
      by_cases h2' : t ≤ 1/3
      · exact piece R r t 4 1 (9/50) (1/7) (1/3) t41 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h2'
      by_cases h3 : t ≤ 3/4
      · exact piece R r t 2 1 (9/50) (1/3) (3/4) t21 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h3
      · exact piece R r t 1 1 (9/50) (3/4) 1 t11 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) ht1
    · push Not at s9 s17 s37
      by_cases h1 : t ≤ 1/9
      · exact piece R r t 3 0 (9/82) 0 (1/9) t30 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) ht0 h1
      by_cases h2' : t ≤ 1/5
      · exact piece R r t 6 1 (9/82) (1/9) (1/5) t61 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h2'
      by_cases h3 : t ≤ 1/3
      · exact piece R r t 4 1 (9/82) (1/5) (1/3) t41 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h3
      by_cases h4 : t ≤ 2/3
      · exact piece R r t 2 1 (9/82) (1/3) (2/3) t21 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h4
      · exact piece R r t 1 1 (9/82) (2/3) 1 t11 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) ht1
    · push Not at s9 s17 s37 s101
      by_cases h1 : t ≤ 1/10
      · exact piece R r t 3 0 (1/10) 0 (1/10) t30 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) ht0 h1
      by_cases h2' : t ≤ 1/8
      · exact piece R r t 10 1 (1/10) (1/10) (1/8) t101 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h2'
      by_cases h3 : t ≤ 1/5
      · exact piece R r t 6 1 (1/10) (1/8) (1/5) t61 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h3
      by_cases h4 : t ≤ 1/3
      · exact piece R r t 4 1 (1/10) (1/5) (1/3) t41 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h4
      by_cases h5 : t ≤ 2/3
      · exact piece R r t 2 1 (1/10) (1/3) (2/3) t21 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) h5
      · exact piece R r t 1 1 (1/10) (2/3) 1 t11 (by norm_num; linarith) hc (by norm_num)
          (by norm_num) (by norm_num) (by linarith) ht1
