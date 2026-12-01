import OMAStatements.S_mo_141185
import Mathlib

namespace OMA.S_mo_141185

theorem hasDerivAt_Li2_series (z : ℝ) (hz : |z| < 1) :
    HasDerivAt Li2 (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
  obtain ⟨r, hr1, hr⟩ := exists_between hz
  have hr0 : 0 ≤ r := (abs_nonneg z).trans hr1.le
  have hsum : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (y : ℝ) => y ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (g' := fun (k : ℕ) (y : ℝ) => y ^ k / ((k : ℝ) + 1)) (u := fun k => r ^ k) (t := Set.Ioo (-r) r)
    (y₀ := 0) (y := z) hsum isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro n y _
    have := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
    refine this.congr_deriv ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro n y hy
    have hy' : |y| ≤ r := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ) + 1)]
    calc |y| ^ n / ((n : ℝ) + 1) ≤ |y| ^ n := div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      _ ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hy' n
  · exact ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg z]⟩
  · simp
  · exact ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩


theorem hasDerivAt_Li2 (z : ℝ) (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasDerivAt Li2 (-Real.log (1 - z) / z) z := by
  have h := hasDerivAt_Li2_series z hz
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left z⁻¹
  have e : ∑' k : ℕ, z ^ k / ((k : ℝ) + 1) = -Real.log (1 - z) / z := by
    have : (fun n : ℕ => z⁻¹ * (z ^ (n + 1) / ((n : ℝ) + 1))) = fun k : ℕ => z ^ k / ((k : ℝ) + 1) := by
      funext n; field_simp; ring
    rw [this] at hs
    rw [hs.tsum_eq]; field_simp
  rwa [e] at h

/-- the combination whose vanishing is the claim, with t = 1/x -/
noncomputable def G (s : ℝ) : ℝ :=
  Li2 ((2 * s - 1) ^ 2) - 4 * Li2 (2 * s - 1) + 4 * Li2 (2 - s⁻¹) - Li2 (2 * s⁻¹ - (s⁻¹) ^ 2)

theorem arg_lt (s : ℝ) (h1 : 1 / 2 ≤ s) (h2 : s < 1) :
    |(2 * s - 1) ^ 2| < 1 ∧ |2 * s - 1| < 1 ∧ |2 - s⁻¹| < 1 ∧ |2 * s⁻¹ - (s⁻¹) ^ 2| < 1 := by
  have hs : 0 < s := by linarith
  have hi : 1 < s⁻¹ := by rw [lt_inv_comm₀ one_pos hs]; simpa using h2
  have hi2 : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs two_pos]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> nlinarith

theorem hasDerivAt_G (s : ℝ) (h1 : 1 / 2 ≤ s) (h2 : s < 1) :
    HasDerivAt G ((∑' k : ℕ, ((2 * s - 1) ^ 2) ^ k / ((k : ℝ) + 1)) * (2 * (2 * s - 1) * 2)
      - 4 * ((∑' k : ℕ, (2 * s - 1) ^ k / ((k : ℝ) + 1)) * 2)
      + 4 * ((∑' k : ℕ, (2 - s⁻¹) ^ k / ((k : ℝ) + 1)) * (s ^ 2)⁻¹)
      - (∑' k : ℕ, (2 * s⁻¹ - (s⁻¹) ^ 2) ^ k / ((k : ℝ) + 1)) *
          (2 * (-(s ^ 2)⁻¹) - 2 * s⁻¹ * (-(s ^ 2)⁻¹))) s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  obtain ⟨a1, a2, a3, a4⟩ := arg_lt s h1 h2
  have hA : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have hA2 : HasDerivAt (fun s : ℝ => (2 * s - 1) ^ 2) (2 * (2 * s - 1) * 2) s := by
    refine (hA.pow 2).congr_deriv ?_
    simp
  have hI : HasDerivAt (fun s : ℝ => s⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
  have hB : HasDerivAt (fun s : ℝ => 2 - s⁻¹) ((s ^ 2)⁻¹) s := by
    simpa using hI.const_sub 2
  have hC : HasDerivAt (fun s : ℝ => 2 * s⁻¹ - (s⁻¹) ^ 2)
      (2 * (-(s ^ 2)⁻¹) - 2 * s⁻¹ * (-(s ^ 2)⁻¹)) s := by
    refine ((hI.const_mul 2).sub (hI.pow 2)).congr_deriv ?_
    simp
  have t1 := (hasDerivAt_Li2_series _ a1).comp s hA2
  have t2 := (hasDerivAt_Li2_series _ a2).comp s hA
  have t3 := (hasDerivAt_Li2_series _ a3).comp s hB
  have t4 := (hasDerivAt_Li2_series _ a4).comp s hC
  have := ((t1.sub (t2.const_mul 4)).add (t3.const_mul 4)).sub t4
  exact this


theorem tsum_eq_log (z : ℝ) (hz : |z| < 1) (hz0 : z ≠ 0) :
    ∑' k : ℕ, z ^ k / ((k : ℝ) + 1) = -Real.log (1 - z) / z := by
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left z⁻¹
  have : (fun n : ℕ => z⁻¹ * (z ^ (n + 1) / ((n : ℝ) + 1))) = fun k : ℕ => z ^ k / ((k : ℝ) + 1) := by
    funext n; field_simp; ring
  rw [this] at hs
  rw [hs.tsum_eq]; field_simp

theorem G_deriv_zero (s : ℝ) (h1 : 1 / 2 < s) (h2 : s < 1) :
    ((∑' k : ℕ, ((2 * s - 1) ^ 2) ^ k / ((k : ℝ) + 1)) * (2 * (2 * s - 1) * 2)
      - 4 * ((∑' k : ℕ, (2 * s - 1) ^ k / ((k : ℝ) + 1)) * 2)
      + 4 * ((∑' k : ℕ, (2 - s⁻¹) ^ k / ((k : ℝ) + 1)) * (s ^ 2)⁻¹)
      - (∑' k : ℕ, (2 * s⁻¹ - (s⁻¹) ^ 2) ^ k / ((k : ℝ) + 1)) *
          (2 * (-(s ^ 2)⁻¹) - 2 * s⁻¹ * (-(s ^ 2)⁻¹))) = 0 := by
  have hs : 0 < s := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := arg_lt s h1.le h2
  have hA : 2 * s - 1 ≠ 0 := by linarith
  have hB : 2 - s⁻¹ ≠ 0 := by
    have : s⁻¹ < 2 := by rw [inv_lt_comm₀ hs two_pos]; linarith
    linarith
  have hC : 2 * s⁻¹ - (s⁻¹) ^ 2 ≠ 0 := by
    have hi : 1 < s⁻¹ := by rw [lt_inv_comm₀ one_pos hs]; simpa using h2
    have : s⁻¹ < 2 := by rw [inv_lt_comm₀ hs two_pos]; linarith
    have : 2 * s⁻¹ - (s⁻¹) ^ 2 = s⁻¹ * (2 - s⁻¹) := by ring
    rw [this]; exact mul_ne_zero (by positivity) hB
  rw [tsum_eq_log _ a1 (pow_ne_zero 2 hA), tsum_eq_log _ a2 hA, tsum_eq_log _ a3 hB,
    tsum_eq_log _ a4 hC]
  have hs1 : 0 < 1 - s := by linarith
  have e1 : 1 - (2 * s - 1) ^ 2 = 4 * s * (1 - s) := by ring
  have e2 : 1 - (2 * s - 1) = 2 * (1 - s) := by ring
  have e3 : 1 - (2 - s⁻¹) = (1 - s) / s := by field_simp; ring
  have e4 : 1 - (2 * s⁻¹ - (s⁻¹) ^ 2) = ((1 - s) / s) ^ 2 := by field_simp; ring
  have l1 : Real.log (4 * s * (1 - s)) = 2 * Real.log 2 + Real.log s + Real.log (1 - s) := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_mul (by positivity) hs1.ne', Real.log_mul (by norm_num) hs.ne', this,
      Real.log_pow]
    push_cast; ring
  have l2 : Real.log (2 * (1 - s)) = Real.log 2 + Real.log (1 - s) :=
    Real.log_mul (by norm_num) hs1.ne'
  have l3 : Real.log ((1 - s) / s) = Real.log (1 - s) - Real.log s :=
    Real.log_div hs1.ne' hs.ne'
  have l4 : Real.log (((1 - s) / s) ^ 2) = 2 * (Real.log (1 - s) - Real.log s) := by
    rw [Real.log_pow, l3]; push_cast; ring
  rw [e1, e3, e4, e2, l1, l3, l4, l2]
  field_simp
  ring


theorem Li2_zero : Li2 0 = 0 := by
  simp [Li2]

theorem G_zero (t : ℝ) (h1 : 1 / 2 < t) (h2 : t < 1) : G t = 0 := by
  have hcont : ContinuousOn G (Set.Icc (1 / 2) t) := fun s hs =>
    (hasDerivAt_G s hs.1 (lt_of_le_of_lt hs.2 h2)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ G (Set.Ioo (1 / 2 : ℝ) t) := fun s hs =>
    (hasDerivAt_G s hs.1.le (lt_trans hs.2 h2)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope G h1 hcont hdiff
  rw [(hasDerivAt_G c hc.1.le (lt_trans hc.2 h2)).deriv, G_deriv_zero c hc.1 (lt_trans hc.2 h2)] at hcd
  have hG0 : G (1 / 2) = 0 := by
    simp only [G]; norm_num [Li2_zero]
  have hne : t - 1 / 2 ≠ 0 := by linarith
  rw [hG0] at hcd
  have := hcd.symm
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · simpa using h
  · exact absurd h hne

theorem main_proof : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 1 < x → x < 2 → x ^ n * (2 - x) = 1 →
    Li2 (1 / x ^ (2 * n + 2)) - 4 * Li2 (1 / x ^ (n + 1)) + 4 * Li2 (1 / x ^ n)
      - Li2 (1 / x ^ (n - 1)) = 0 := by
  intro n hn x hx1 hx2 hx
  have hx0 : 0 < x := by linarith
  set t := x⁻¹ with ht
  have ht1 : 1 / 2 < t := by rw [ht, lt_inv_comm₀ (by norm_num) hx0]; linarith
  have ht2 : t < 1 := by rw [ht]; exact inv_lt_one_of_one_lt₀ hx1
  have htn : t ^ n = 2 - x := by
    have : x ^ n ≠ 0 := by positivity
    rw [ht, inv_pow]
    field_simp
    linarith
  have hxt : x = t⁻¹ := by rw [ht, inv_inv]
  have ht0 : t ≠ 0 := by positivity
  have e1 : 1 / x ^ (n + 1) = 2 * t - 1 := by
    rw [one_div, ← inv_pow, ← ht, pow_succ, htn, hxt]; field_simp
  have e2 : 1 / x ^ (2 * n + 2) = (2 * t - 1) ^ 2 := by
    rw [← e1, one_div_pow, ← pow_mul, show 2 * n + 2 = (n + 1) * 2 by ring]
  have e3 : 1 / x ^ n = 2 - t⁻¹ := by
    rw [one_div, ← inv_pow, ← ht, htn, hxt]
  have e4 : 1 / x ^ (n - 1) = 2 * t⁻¹ - (t⁻¹) ^ 2 := by
    have : t ^ n = t ^ (n - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [one_div, ← inv_pow, ← ht]
    have h' : t ^ (n - 1) = (2 - t⁻¹) * t⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ ht0, ← this, htn, hxt]
    rw [h']; ring
  rw [e1, e2, e3, e4]
  have := G_zero t ht1 ht2
  simpa [G] using this

end OMA.S_mo_141185

theorem OMA.solution : type_of% @OMA.S_mo_141185.main :=
  OMA.S_mo_141185.main_proof
