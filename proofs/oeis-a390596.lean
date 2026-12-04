import OMAStatements.S_oeis_a390596

open OMA.S_oeis_a390596

namespace A390596

noncomputable def logSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 - x) ^ (i + 1) / ((i : ℝ) + 1)

lemma logSum_error {x : ℝ} (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1) :
    |logSum x n + Real.log x| ≤ (1 - x) ^ (n + 1) / x := by
  have hn : 0 ≤ 1 - x := sub_nonneg.mpr hx'
  have ht : |1 - x| < 1 := by rw [abs_of_nonneg hn]; linarith
  have he := Real.abs_log_sub_add_sum_range_le ht n
  rwa [abs_of_nonneg hn, sub_sub_cancel] at he

lemma negLog_interval {x a b l u : ℝ} (n : ℕ)
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1)
    (hl : l < logSum b n - (1 - b) ^ (n + 1) / b)
    (hu : logSum a n + (1 - a) ^ (n + 1) / a < u) :
    l < -Real.log x ∧ -Real.log x < u := by
  have h₁ := abs_le.mp (logSum_error n (ha.trans_le (hax.trans hxb)) hb)
  have h₂ := abs_le.mp (logSum_error n ha (le_trans (hax.trans hxb) hb))
  have h₃ := Real.log_le_log (ha.trans_le hax) hxb
  have h₄ := Real.log_le_log ha hax
  constructor
  · linarith only [h₁.2, h₃, hl]
  · linarith only [h₂.1, h₄, hu]

end A390596

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a390596.main := by
  have log2 :
      0.693147180559945309417232121458176568074 < Real.log 2 ∧
        Real.log 2 < 0.693147180559945309417232121458176568077 := by
    have H := A390596.negLog_interval (x := (1 : ℝ) / 2) 140
      (by norm_num) (le_refl _) (le_refl _) (by norm_num)
      (l := 0.693147180559945309417232121458176568074)
      (u := 0.693147180559945309417232121458176568077)
      (by norm_num [A390596.logSum, Finset.sum_range_succ])
      (by norm_num [A390596.logSum, Finset.sum_range_succ])
    simpa only [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub, neg_neg] using H
  have log32 :
      0.405465108108164381978013115464349136570 < -(Real.log 2 - Real.log 3) ∧
        -(Real.log 2 - Real.log 3) < 0.405465108108164381978013115464349136573 := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    refine A390596.negLog_interval 87 ?_ (le_refl _) (le_refl _) ?_ ?_ ?_
    all_goals norm_num [A390596.logSum, Finset.sum_range_succ]
  have log3_pos : 0 < Real.log 3 := by
    linarith only [log2.1, log32.1]
  let p : ℝ := Real.log 2 / Real.log 3
  let q : ℝ := 1 - p
  have p_lower : 0.630929753571457437099527114342760853 < p := by
    apply (lt_div_iff₀ log3_pos).2
    linarith only [log2.1, log32.2]
  have p_upper : p < 0.630929753571457437099527114342760856 := by
    apply (div_lt_iff₀ log3_pos).2
    linarith only [log2.2, log32.1]
  have q_lower : 0.369070246428542562900472885657239144 < q := by
    change _ < 1 - p
    linarith only [p_upper]
  have q_upper : q < 0.369070246428542562900472885657239147 := by
    change 1 - p < _
    linarith only [p_lower]
  have p_pos : 0 < p := lt_trans (by norm_num) p_lower
  have q_pos : 0 < q := lt_trans (by norm_num) q_lower
  have logp :
      0.46056074819836334318677349031716345 < -Real.log p ∧
        -Real.log p < 0.46056074819836334318677349031716348 := by
    refine A390596.negLog_interval 95 ?_ p_lower.le p_upper.le ?_ ?_ ?_
    all_goals norm_num [A390596.logSum, Finset.sum_range_succ]
  have logq :
      0.9967682833345789987082211800295268 < -Real.log q ∧
        -Real.log q < 0.9967682833345789987082211800295271 := by
    have H :
        0.30362110277463368929098905857135032 < -Real.log (2 * q) ∧
          -Real.log (2 * q) < 0.30362110277463368929098905857135035 := by
      refine A390596.negLog_interval 70
        (a := 2 * 0.369070246428542562900472885657239144)
        (b := 2 * 0.369070246428542562900472885657239147)
        ?_ (mul_le_mul_of_nonneg_left q_lower.le (by norm_num))
        (mul_le_mul_of_nonneg_left q_upper.le (by norm_num)) ?_ ?_ ?_
      all_goals norm_num [A390596.logSum, Finset.sum_range_succ]
    rw [Real.log_mul (by norm_num) q_pos.ne'] at H
    constructor
    · linarith only [H.1, log2.1]
    · linarith only [H.2, log2.2]
  have entropy : h p = p * (-Real.log p) + q * (-Real.log q) := by
    change h p = p * (-Real.log p) + (1 - p) * (-Real.log (1 - p))
    unfold h
    ring
  have entropy_lower : 0.65845899532792785003294466991237 < h p := by
    have hp := mul_lt_mul p_lower logp.1.le
      (by norm_num : (0 : ℝ) < 0.46056074819836334318677349031716345) p_pos.le
    have hq := mul_lt_mul q_lower logq.1.le
      (by norm_num : (0 : ℝ) < 0.9967682833345789987082211800295268) q_pos.le
    rw [entropy]
    linarith only [hp, hq]
  have entropy_upper : h p < 0.65845899532792785003294466991238 := by
    have hp := mul_lt_mul p_upper logp.2.le
      (lt_trans (by norm_num) logp.1) (by norm_num : (0 : ℝ) ≤ 0.630929753571457437099527114342760856)
    have hq := mul_lt_mul q_upper logq.2.le
      (lt_trans (by norm_num) logq.1) (by norm_num : (0 : ℝ) ≤ 0.369070246428542562900472885657239147)
    rw [entropy]
    linarith only [hp, hq]
  have lo :
      0.03468818523201745938428745154618484 <
        -Real.log ((1.931813106466875447211075835606 : ℝ) / 2) := by
    exact (A390596.negLog_interval 28 (by norm_num) (le_refl _) (le_refl _) (by norm_num)
      (by norm_num [A390596.logSum, Finset.sum_range_succ])
      (u := 0.03468818523201745938428745154618487)
      (by norm_num [A390596.logSum, Finset.sum_range_succ])).1
  have hi :
      -Real.log ((1.931813106466875447211075835607 : ℝ) / 2) <
        0.03468818523201745938428745154566723 := by
    exact (A390596.negLog_interval 28 (by norm_num) (le_refl _) (le_refl _) (by norm_num)
      (l := 0.03468818523201745938428745154566720)
      (by norm_num [A390596.logSum, Finset.sum_range_succ])
      (by norm_num [A390596.logSum, Finset.sum_range_succ])).2
  rw [Real.log_div (by norm_num) (by norm_num)] at lo hi
  change (1.931813106466875447211075835606 : ℝ) < Real.exp (h p) ∧
    Real.exp (h p) < (1.931813106466875447211075835607 : ℝ)
  constructor
  · apply (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).1
    rw [Real.log_exp]
    linarith only [lo, log2.2, entropy_lower]
  · apply (Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)).1
    rw [Real.log_exp]
    linarith only [hi, log2.1, entropy_upper]
