import OMAStatements.S_mo_474241
import Mathlib

namespace P474241
open OMA.S_mo_474241

lemma gibbs (p q Q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hQ : 0 < Q) :
    p * Real.log (q / Q) + p - q ≤ p * Real.log (p / Q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  · have e : Real.log (p / Q) = Real.log (p / q) + Real.log (q / Q) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have e2 : Real.log (p / q) = - Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    have h3 := Real.log_le_sub_one_of_pos (show 0 < q / p by positivity)
    have h4 : p * (q / p - 1) = q - p := by field_simp
    rw [e, e2]
    nlinarith

end P474241

open OMA.S_mo_474241 P474241 in
theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  set s : ℝ := min (1/4) (Real.exp L / 8) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1/4 := min_le_left _ _
  have hs2 : s ≤ Real.exp L / 8 := min_le_right _ _
  set u : ℝ := (s + 1/2)^2 with hu
  set v : ℝ := s^2 with hv
  set w : ℝ := 1 - u - v with hw
  have hw0 : 3/8 ≤ w := by rw [hw, hu, hv]; nlinarith
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hsu : Real.sqrt u = s + 1/2 := by rw [hu]; exact Real.sqrt_sq (by linarith)
  have hsv : Real.sqrt v = s := by rw [hv]; exact Real.sqrt_sq hs0.le
  set P : ℝ := s * (s + 1/2) with hP
  have hP0 : 0 < P := by positivity
  set D : ℝ := w + 2 * P with hD
  have hD0 : 0 < D := by positivity
  set m : ℝ := P / D with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m < 1/2 := by
    rw [hm, div_lt_iff₀ hD0]; nlinarith
  have hc1 : Real.log (m / u) + Real.log (m / v) = 2 * Real.log (1 / D) := by
    have huv : u * v = P ^ 2 := by rw [hu, hv, hP]; ring
    have e : m / u * (m / v) = (1 / D) ^ 2 := by
      calc m / u * (m / v) = m ^ 2 / (u * v) := by ring
        _ = (P / D) ^ 2 / P ^ 2 := by rw [huv]
        _ = (1 / D) ^ 2 := by field_simp
    rw [← Real.log_mul (by positivity) (by positivity), e, Real.log_pow]
    push_cast; ring
  have hc2 : (1 - 2 * m) / w = 1 / D := by
    rw [hm, hD]
    field_simp
    ring
  refine ⟨u, v, w, m, hu0, hv0, by linarith, by ring, ⟨hm0.le, hm1.le⟩, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have g1 := gibbs r m u hr0 hm0 hu0
    have g2 := gibbs r m v hr0 hm0 hv0
    have g3 := gibbs (1 - 2 * r) (1 - 2 * m) w (by linarith) (by linarith) (by linarith)
    have hkm : kl u v w m = Real.log (1 / D) := by
      unfold kl
      rw [hc2]
      have : m * Real.log (m / u) + m * Real.log (m / v) = m * (2 * Real.log (1 / D)) := by
        rw [← hc1]; ring
      linarith
    rw [hkm]
    unfold kl
    rw [hc2] at g3
    have : r * Real.log (m / u) + r * Real.log (m / v) = r * (2 * Real.log (1 / D)) := by
      rw [← hc1]; ring
    nlinarith
  · set a : ℝ := Real.sqrt u + Real.sqrt v with ha
    have ha' : a = 2 * s + 1/2 := by rw [ha, hsu, hsv]; ring
    have ha0 : 0 < a := by rw [ha']; positivity
    set b : ℝ := Real.sqrt w with hb
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hbw : b ^ 2 = w := Real.sq_sqrt (by linarith)
    have hab : a ^ 2 / 2 + b ^ 2 = 7 / 8 := by rw [hbw, ha', hw, hu, hv]; ring
    have key : ∀ r ∈ Set.Icc (0:ℝ) (1/2),
        (a * Real.sqrt r + b * Real.sqrt (1 - 2 * r)) ^ 2 + (a * Real.sqrt (1 - 2 * r) -
          2 * b * Real.sqrt r) ^ 2 / 2 = 7 / 8 := by
      rintro r ⟨hr0, hr1⟩
      have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
      have h2 : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt (by linarith)
      have : (a * Real.sqrt r + b * Real.sqrt (1 - 2 * r)) ^ 2 + (a * Real.sqrt (1 - 2 * r) -
          2 * b * Real.sqrt r) ^ 2 / 2 = (a ^ 2 / 2 + b ^ 2) * (2 * Real.sqrt r ^ 2 +
          Real.sqrt (1 - 2 * r) ^ 2) := by ring
      rw [this, hab, h1, h2]; ring
    have hpos : ∀ r, 0 ≤ a * Real.sqrt r + b * Real.sqrt (1 - 2 * r) := fun r => by positivity
    refine ⟨?_, ?_⟩
    · set rs : ℝ := a ^ 2 / (2 * a ^ 2 + 4 * w) with hrs
      have hden : 0 < 2 * a ^ 2 + 4 * w := by nlinarith
      have hrs0 : 0 ≤ rs := by positivity
      have hrs1 : rs ≤ 1/2 := by
        rw [hrs, div_le_iff₀ hden]; nlinarith
      refine ⟨rs, ⟨hrs0, hrs1⟩, ?_⟩
      have hk := key rs ⟨hrs0, hrs1⟩
      have heq : a * Real.sqrt (1 - 2 * rs) = 2 * b * Real.sqrt rs := by
        have h1 : Real.sqrt rs ^ 2 = rs := Real.sq_sqrt hrs0
        have h2 : Real.sqrt (1 - 2 * rs) ^ 2 = 1 - 2 * rs := Real.sq_sqrt (by linarith)
        rw [← pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)]
        rw [mul_pow, mul_pow, mul_pow, h1, h2, hbw, hrs]
        field_simp
        ring
      rw [heq, sub_self] at hk
      have hk' : (a * Real.sqrt rs + b * Real.sqrt (1 - 2 * rs)) ^ 2 = 7 / 8 := by linarith
      have : a * Real.sqrt rs + b * Real.sqrt (1 - 2 * rs) = Real.sqrt (7 / 8) := by
        rw [← hk', Real.sqrt_sq (hpos rs)]
      unfold hell
      rw [← ha, ← hb, this]
    · rintro y ⟨r, hr, rfl⟩
      have hk := key r hr
      have h1 : (a * Real.sqrt r + b * Real.sqrt (1 - 2 * r)) ^ 2 ≤ 7 / 8 := by
        have := div_nonneg (sq_nonneg (a * Real.sqrt (1 - 2 * r) - 2 * b * Real.sqrt r))
          (zero_le_two (α := ℝ))
        linarith
      have h2 := Real.abs_le_sqrt h1
      rw [abs_of_nonneg (hpos r)] at h2
      unfold hell
      rw [← ha, ← hb]
      linarith
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hmu : m / u ≤ 16 * s / 3 := by
      rw [div_le_iff₀ hu0, hm, div_le_iff₀ hD0]
      have h1 : 3/16 ≤ (s + 1/2) * D := by rw [hD]; nlinarith
      have h3 : 1 ≤ 16 / 3 * ((s + 1/2) * D) := by linarith
      have e : 16 * s / 3 * u * D = P * (16 / 3 * ((s + 1/2) * D)) := by rw [hu, hP]; ring
      rw [e]
      exact le_mul_of_one_le_right hP0.le h3
    have := Real.exp_pos L
    linarith only [this, hmu, hs2]
