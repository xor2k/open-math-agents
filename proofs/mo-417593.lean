import OMAStatements.S_mo_417593
import Mathlib

namespace OMA.P417593

open MeasureTheory intervalIntegral Set OMA.S_mo_417593

/-- The example: `L x = log (1 + |x|)`. -/
noncomputable def L (x : ℝ) : ℝ := Real.log (1 + |x|)

lemma L_cont : Continuous L := by
  unfold L
  exact Continuous.log (by fun_prop) (fun x => by positivity)

lemma L_nonneg (x : ℝ) : 0 ≤ L x := Real.log_nonneg (by linarith [abs_nonneg x])

lemma L_mono {x y : ℝ} (h : |x| ≤ |y|) : L x ≤ L y :=
  Real.log_le_log (by linarith [abs_nonneg x]) (by linarith)

lemma L_neg (x : ℝ) : L (-x) = L x := by simp [L]

/-- Mean oscillation is at most twice the mean distance to any constant. -/
lemma meanOsc_le (f : ℝ → ℝ) (hf : Continuous f) (a b c : ℝ) (hab : a < b) :
    meanOsc f a b ≤ 2 * ((b - a)⁻¹ * ∫ y in a..b, |f y - c|) := by
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = average f a b := ⟨_, rfl⟩
  have hm : m = (b - a)⁻¹ * ∫ y in a..b, f y := hm'
  have hi : ∀ d, IntervalIntegrable (fun y => |f y - d|) volume a b := fun d =>
    (by fun_prop : Continuous fun y => |f y - d|).intervalIntegrable _ _
  have h1 : |c - m| ≤ (b - a)⁻¹ * ∫ y in a..b, |f y - c| := by
    have e : c - m = (b - a)⁻¹ * ∫ y in a..b, (c - f y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, hm, smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hL)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hL).le
    calc |∫ y in a..b, (c - f y)| ≤ ∫ y in a..b, |c - f y| := abs_integral_le_integral_abs hab.le
      _ = ∫ y in a..b, |f y - c| := by
          congr 1; ext y; rw [abs_sub_comm]
  have h2 : ∫ y in a..b, |f y - m| ≤ ∫ y in a..b, (|f y - c| + |c - m|) := by
    apply integral_mono_on hab.le (hi m) ((hi c).add intervalIntegrable_const)
    intro y _
    calc |f y - m| = |(f y - c) + (c - m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [intervalIntegral.integral_add (hi c) intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hL).le
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h3
  have h4 : meanOsc f a b = (b - a)⁻¹ * ∫ y in a..b, |f y - m| := by
    unfold meanOsc; rw [hm']
  linarith

/-- The explicit integral behind the BMO bound for the logarithm. -/
lemma P (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in s..t, (Real.log (1 + t) - L x) ≤ t - s := by
  have e : ∫ x in s..t, (Real.log (1 + t) - L x)
      = ∫ x in s..t, (Real.log (1 + t) - Real.log (1 + x)) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hst] at hx
    simp only [L, abs_of_nonneg (hs.trans hx.1)]
  rw [e]
  have hd : ∀ x ∈ uIcc s t, HasDerivAt
      (fun x => x * Real.log (1 + t) - ((1 + x) * Real.log (1 + x) - x))
      (Real.log (1 + t) - Real.log (1 + x)) x := by
    intro x hx
    rw [uIcc_of_le hst] at hx
    have hx0 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have h2 := h1.mul (h1.log hx0)
    have h3 := ((hasDerivAt_id x).mul_const (Real.log (1 + t))).sub (h2.sub (hasDerivAt_id x))
    have h4 : HasDerivAt (fun x => x * Real.log (1 + t) - ((1 + x) * Real.log (1 + x) - x))
        _ x := h3
    exact h4.congr_deriv (by field_simp; ring)
  have hint : IntervalIntegrable (fun x => Real.log (1 + t) - Real.log (1 + x)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    rw [uIcc_of_le hst] at hx
    linarith [hx.1]
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  have h5 : Real.log (1 + s) ≤ Real.log (1 + t) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + s) (sub_nonneg.2 h5)]

lemma phi_int (c a b : ℝ) : IntervalIntegrable (fun x => c - L x) volume a b :=
  (by have := L_cont; fun_prop : Continuous fun x => c - L x).intervalIntegrable _ _

lemma refl_int (c a b : ℝ) :
    ∫ x in a..b, (c - L x) = ∫ x in (-b)..(-a), (c - L x) := by
  rw [← integral_comp_neg (fun x => c - L x)]
  simp only [L_neg]

/-- The mean distance of `L` to `log (1 + max |a| |b|)` on `[a, b]` is at most `2`. -/
lemma Q (a b : ℝ) (hab : a < b) :
    ∫ x in a..b, (Real.log (1 + max |a| |b|) - L x) ≤ 2 * (b - a) := by
  rcases le_or_gt 0 a with ha | ha
  · have hb : 0 ≤ b := by linarith
    have hM : max |a| |b| = b := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact max_eq_right hab.le
    rw [hM]
    linarith [P a b ha hab.le]
  rcases le_or_gt b 0 with hb | hb
  · have hM : max |a| |b| = -a := by
      rw [abs_of_neg ha, abs_of_nonpos hb]; exact max_eq_left (by linarith)
    rw [hM, refl_int]
    linarith [P (-b) (-a) (by linarith) (by linarith)]
  · set M := max |a| |b| with hMdef
    have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
    have haM : -M ≤ a := by
      have : |a| ≤ M := le_max_left _ _
      rw [abs_of_neg ha] at this; linarith
    have hbM : b ≤ M := by
      have : |b| ≤ M := le_max_right _ _
      rw [abs_of_pos hb] at this; linarith
    have hML : M ≤ b - a := by
      rcases max_cases |a| |b| with ⟨h, _⟩ | ⟨h, _⟩
      · rw [hMdef, h, abs_of_neg ha]; linarith
      · rw [hMdef, h, abs_of_pos hb]; linarith
    have hnn : ∀ x ∈ Ioc (-M) M, 0 ≤ Real.log (1 + M) - L x := by
      intro x hx
      have hx' : |x| ≤ M := abs_le.2 ⟨hx.1.le, hx.2⟩
      have : L x ≤ Real.log (1 + M) :=
        Real.log_le_log (by linarith [abs_nonneg x]) (by linarith)
      linarith
    have h1 : ∫ x in a..b, (Real.log (1 + M) - L x)
        ≤ ∫ x in (-M)..M, (Real.log (1 + M) - L x) :=
      integral_mono_interval haM hab.le hbM
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hnn)) (phi_int _ _ _)
    have h2 := integral_add_adjacent_intervals (phi_int (Real.log (1 + M)) (-M) 0)
      (phi_int (Real.log (1 + M)) 0 M)
    have h3 := refl_int (Real.log (1 + M)) (-M) 0
    rw [neg_zero, neg_neg] at h3
    have h4 := P 0 M le_rfl hM0
    linarith

lemma L_lip (x y : ℝ) : |L x - L y| ≤ |x - y| := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Real.log (1 + u) - Real.log (1 + v) ≤ |u - v| := by
    intro u v hu hv
    have hv1 : (0 : ℝ) < 1 + v := by linarith
    have hu1 : (0 : ℝ) < 1 + u := by linarith
    rw [← Real.log_div hu1.ne' hv1.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu1 hv1)
    have h2 : (1 + u) / (1 + v) - 1 ≤ |u - v| := by
      rw [sub_le_iff_le_add, div_le_iff₀ hv1]
      nlinarith [le_abs_self (u - v), abs_nonneg (u - v)]
    linarith
  have h := abs_abs_sub_abs_le_abs_sub x y
  have h1 := key |x| |y| (abs_nonneg x) (abs_nonneg y)
  have h2 := key |y| |x| (abs_nonneg y) (abs_nonneg x)
  rw [abs_sub_comm |y| |x|] at h2
  unfold L
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma L_vmo : IsVMO L := by
  refine ⟨⟨L_cont.locallyIntegrable, 4, ?_⟩, ?_⟩
  · intro a b hab
    have hL : 0 < b - a := sub_pos.2 hab
    refine (meanOsc_le L L_cont a b (Real.log (1 + max |a| |b|)) hab).trans ?_
    have e : ∫ y in a..b, |L y - Real.log (1 + max |a| |b|)|
        = ∫ y in a..b, (Real.log (1 + max |a| |b|) - L y) := by
      apply integral_congr
      intro y hy
      rw [uIcc_of_le hab.le] at hy
      have hy' : |y| ≤ max |a| |b| := by
        rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; exact le_max_of_le_right (hy.2.trans (le_abs_self b))
        · rw [h]; exact le_max_of_le_left (by linarith [neg_abs_le a, hy.1])
      have : L y ≤ Real.log (1 + max |a| |b|) :=
        Real.log_le_log (by linarith [abs_nonneg y]) (by linarith)
      show |L y - Real.log (1 + max |a| |b|)| = Real.log (1 + max |a| |b|) - L y
      rw [abs_of_nonpos (by linarith)]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (Q a b hab) (inv_pos.2 hL).le
    rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, inv_mul_cancel₀ hL.ne'] at h1
    linarith
  · intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    intro a b hab hlt
    have hL : 0 < b - a := sub_pos.2 hab
    refine lt_of_le_of_lt (meanOsc_le L L_cont a b (L a) hab) ?_
    have h1 : ∫ y in a..b, |L y - L a| ≤ ∫ y in a..b, (b - a) := by
      apply integral_mono_on hab.le
        ((by have := L_cont; fun_prop : Continuous fun y => |L y - L a|).intervalIntegrable _ _)
        intervalIntegrable_const
      intro y hy
      refine (L_lip y a).trans ?_
      rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hL).le
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h2
    linarith

lemma notBMO (C : ℝ) : ∃ a b : ℝ, a < b ∧ C < meanOsc (fun x => L x * L x) a b := by
  have hlpos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  generalize hl : Real.log (4 / 3) = l at hlpos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * |C| / l + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Real.exp K + 2 := ⟨_, rfl⟩
  have hN2 : 2 < N := by rw [hN]; linarith [Real.exp_pos K]
  refine ⟨0, N, by linarith, ?_⟩
  have hc : Continuous (fun x => L x * L x) := L_cont.mul L_cont
  unfold meanOsc
  generalize average (fun x => L x * L x) 0 N = m
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun y => |L y * L y - m|) volume p q := fun p q =>
    (by have := L_cont; fun_prop : Continuous fun y => |L y * L y - m|).intervalIntegrable _ _
  have hu : 0 ≤ L (N / 4) := L_nonneg _
  have hv : K ≤ L (N / 2) := by
    have : Real.log (Real.exp K) ≤ L (N / 2) := by
      unfold L
      apply Real.log_le_log (Real.exp_pos K)
      rw [abs_of_pos (by linarith), hN]; linarith [Real.exp_pos K]
    rwa [Real.log_exp] at this
  have huv : l ≤ L (N / 2) - L (N / 4) := by
    have : l + L (N / 4) ≤ L (N / 2) := by
      unfold L
      rw [abs_of_pos (by linarith : 0 < N / 4), abs_of_pos (by linarith : 0 < N / 2), ← hl,
        ← Real.log_mul (by norm_num) (by linarith)]
      apply Real.log_le_log (by nlinarith)
      linarith
    linarith
  obtain ⟨u, hud⟩ : ∃ u : ℝ, L (N / 4) = u := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ, L (N / 2) = v := ⟨_, rfl⟩
  rw [hud] at hu huv
  rw [hvd] at hv huv
  have hd : 0 ≤ (v * v - u * u) / 2 := by nlinarith
  have hsplit := integral_add_adjacent_intervals (hi 0 (N / 4)) (hi (N / 4) (N / 2))
  have hsplit2 := integral_add_adjacent_intervals (hi 0 (N / 2)) (hi (N / 2) N)
  have hnn : ∀ p q : ℝ, p ≤ q → 0 ≤ ∫ y in p..q, |L y * L y - m| := fun p q hpq =>
    integral_nonneg hpq (fun y _ => abs_nonneg _)
  have key : N / 4 * ((v * v - u * u) / 2) ≤ ∫ y in (0 : ℝ)..N, |L y * L y - m| := by
    rcases le_or_gt ((u * u + v * v) / 2) m with hm | hm
    · have h1 : ∫ _y in (0 : ℝ)..(N / 4), ((v * v - u * u) / 2)
          ≤ ∫ y in (0 : ℝ)..(N / 4), |L y * L y - m| := by
        apply integral_mono_on (by linarith) intervalIntegrable_const (hi _ _)
        intro y hy
        have h2 : L y ≤ L (N / 4) :=
          L_mono (by rw [abs_of_nonneg hy.1, abs_of_pos (by linarith)]; exact hy.2)
        rw [hud] at h2
        have h3 : L y * L y ≤ u * u := mul_le_mul h2 h2 (L_nonneg y) hu
        have := neg_abs_le (L y * L y - m)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have := hnn (N / 4) (N / 2) (by linarith)
      have := hnn (N / 2) N (by linarith)
      linarith
    · have h1 : ∫ _y in (N / 2)..N, ((v * v - u * u) / 2)
          ≤ ∫ y in (N / 2)..N, |L y * L y - m| := by
        apply integral_mono_on (by linarith) intervalIntegrable_const (hi _ _)
        intro y hy
        have hy0 : 0 ≤ y := by linarith [hy.1]
        have h2 : L (N / 2) ≤ L y :=
          L_mono (by rw [abs_of_nonneg hy0, abs_of_pos (by linarith)]; exact hy.1)
        rw [hvd] at h2
        have h3 : v * v ≤ L y * L y := mul_le_mul h2 h2 (by linarith [L_nonneg (N / 2)]) (L_nonneg y)
        have := le_abs_self (L y * L y - m)
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have := hnn 0 (N / 2) (by linarith)
      have : N / 4 * ((v * v - u * u) / 2) ≤ (N - N / 2) * ((v * v - u * u) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hd
      linarith
  have hNpos : 0 < N - 0 := by linarith
  have h6 := mul_le_mul_of_nonneg_left key (inv_pos.2 hNpos).le
  have h7 : (N - 0)⁻¹ * (N / 4 * ((v * v - u * u) / 2)) = (v * v - u * u) / 8 := by
    field_simp
    ring
  have h8 : l * K = 8 * |C| + l := by
    rw [hK]; field_simp
  have h9 : l * K ≤ v * v - u * u := by nlinarith
  have := le_abs_self C
  linarith

end OMA.P417593

theorem OMA.solution : type_of% @OMA.S_mo_417593.main := by
  refine ⟨OMA.P417593.L, OMA.P417593.L, OMA.P417593.L_vmo, OMA.P417593.L_vmo, ?_⟩
  rintro ⟨⟨_, C, hC⟩, _⟩
  obtain ⟨a, b, hab, h⟩ := OMA.P417593.notBMO C
  exact absurd (hC a b hab) (not_le.2 h)
