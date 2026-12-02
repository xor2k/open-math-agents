import OMAReductions.R_oeis_a053182_R1
import Mathlib

namespace OMA.A053182H3
open Filter Asymptotics
open scoped Topology

lemma lg_pos {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t := Real.log_pos (by linarith)

lemma deriv_F {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun t : ℝ => t / Real.log t ^ 2)
      (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3) t := by
  have hl := lg_pos ht
  have h := (hasDerivAt_id t).div ((Real.hasDerivAt_log (by linarith)).pow 2) (pow_pos hl 2).ne'
  have e1 : (fun t : ℝ => t / Real.log t ^ 2) = id / Real.log ^ 2 := rfl
  rw [e1]
  refine h.congr_deriv ?_
  show (1 * (Real.log t ^ 2) - t * ((2:ℕ) * Real.log t ^ (2 - 1) * t⁻¹)) / (Real.log t ^ 2) ^ 2 = _
  have ht0 : t ≠ 0 := by linarith
  have hl0 : Real.log t ≠ 0 := hl.ne'
  field_simp
  push_cast
  ring

lemma cont_inv_pow (n : ℕ) {x : ℝ} (hx : 2 ≤ x) : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  refine continuousOn_const.div ((Real.continuousOn_log.mono ?_).pow n) ?_
  · intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]
  · intro t ht; exact (pow_pos (lg_pos ht.1) n).ne'

lemma ftc {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 =
      x / Real.log x ^ 2 - 2 / Real.log 2 ^ 2 + 2 * ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 3 := by
  have hd : ∀ t ∈ Set.uIcc (2:ℝ) x, HasDerivAt (fun t : ℝ => t / Real.log t ^ 2)
      (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact deriv_F ht.1
  have i2 := (cont_inv_pow 2 hx).intervalIntegrable (μ := MeasureTheory.volume)
  have i3 := (cont_inv_pow 3 hx).intervalIntegrable (μ := MeasureTheory.volume)
  have hi : IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2 - 2 / Real.log t ^ 3)
      MeasureTheory.volume 2 x := by
    have := i2.sub (i3.const_mul 2)
    convert this using 2 with t
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_sub i2 (by convert i3.const_mul 2 using 2 with t; ring)] at e
  rw [show (∫ t in (2:ℝ)..x, 2 / Real.log t ^ 3) = 2 * ∫ t in (2:ℝ)..x, 1 / Real.log t ^ 3 by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring] at e
  linarith

lemma cont_inv3 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 3) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine continuousOn_const.div ((Real.continuousOn_log.mono ?_).pow 3) ?_
  · intro t ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]
  · intro t ht; exact (pow_pos (lg_pos (ha.trans ht.1)) 3).ne'

lemma gbound {x : ℝ} (hx : 4 ≤ x) :
    0 ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 3 ∧
    ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 3 ≤
      Real.sqrt x * (1 / Real.log 2 ^ 3) + x * (8 / Real.log x ^ 3) := by
  have hs2 : 2 ≤ Real.sqrt x := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsx : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hlx := lg_pos (show (2:ℝ) ≤ x by linarith)
  constructor
  · apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have := lg_pos ht.1
    positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont_inv3 le_rfl hs2) (cont_inv3 hs2 hsx)]
  have b1 : ∫ t in (2:ℝ)..Real.sqrt x, 1 / Real.log t ^ 3 ≤
      ∫ t in (2:ℝ)..Real.sqrt x, (1 / Real.log 2 ^ 3) := by
    apply intervalIntegral.integral_mono_on hs2 (cont_inv3 le_rfl hs2) (by simp)
    intro t ht
    have h2 := lg_pos (le_refl (2:ℝ))
    have hle : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
    gcongr
  have b2 : ∫ t in Real.sqrt x..x, 1 / Real.log t ^ 3 ≤
      ∫ t in Real.sqrt x..x, (8 / Real.log x ^ 3) := by
    apply intervalIntegral.integral_mono_on hsx (cont_inv3 hs2 hsx) (by simp)
    intro t ht
    have hls : Real.log x / 2 ≤ Real.log t := by
      rw [← Real.log_sqrt (by linarith)]
      exact Real.log_le_log (by linarith) ht.1
    have hp : 0 < Real.log x / 2 := by positivity
    calc 1 / Real.log t ^ 3 ≤ 1 / (Real.log x / 2) ^ 3 := by gcongr
      _ = 8 / Real.log x ^ 3 := by field_simp; ring
  rw [intervalIntegral.integral_const] at b1 b2
  simp only [smul_eq_mul] at b1 b2
  have h2 := lg_pos (le_refl (2:ℝ))
  have p1 : 0 ≤ 1 / Real.log 2 ^ 3 := by positivity
  have p2 : 0 ≤ 8 / Real.log x ^ 3 := by positivity
  nlinarith

lemma T1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simpa using this

lemma T2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝 0) := by
  have h := (T1.comp Real.tendsto_sqrt_atTop).const_mul 4
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Function.comp, Real.log_sqrt hx]
  ring

lemma T3 : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) := by
  exact (Real.tendsto_log_atTop.inv_tendsto_atTop).congr (fun x => by simp)

theorem H3' : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) ~[atTop]
    (fun x : ℝ => x / (Real.log x) ^ 2) := by
  set c : ℝ := 2 / Real.log 2 ^ 2
  have hc : 0 ≤ c := by positivity
  have hB : Tendsto (fun x : ℝ => c * (Real.log x ^ 2 / x) +
      2 * (1 / Real.log 2 ^ 3) * (Real.log x ^ 2 / Real.sqrt x) + 16 * (1 / Real.log x))
      atTop (𝓝 0) := by
    have := ((T1.const_mul c).add ((T2.const_mul (2 * (1 / Real.log 2 ^ 3))))).add (T3.const_mul 16)
    simpa using this
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    have hlx := lg_pos (show (2:ℝ) ≤ x by linarith)
    have hx0 : 0 < x := by linarith
    obtain ⟨g0, g1⟩ := gbound hx
    set g := ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 3
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    simp only [Pi.sub_apply]
    rw [ftc (by linarith)]
    rw [Real.norm_eq_abs, abs_le]
    have hv : 0 < x / Real.log x ^ 2 := by positivity
    have e : (x / Real.log x ^ 2 - c + 2 * g - x / Real.log x ^ 2) / (x / Real.log x ^ 2)
        = (2 * g - c) * (Real.log x ^ 2 / x) := by field_simp; ring
    have e2 : c * (Real.log x ^ 2 / x) + 2 * (1 / Real.log 2 ^ 3) * (Real.log x ^ 2 / Real.sqrt x)
        + 16 * (1 / Real.log x) = (c + 2 * (Real.sqrt x * (1 / Real.log 2 ^ 3) + x * (8 / Real.log x ^ 3)))
          * (Real.log x ^ 2 / x) := by
      have e3 : Real.log x ^ 2 / Real.sqrt x = Real.sqrt x * (Real.log x ^ 2 / x) := by
        rw [div_eq_iff hs.ne']
        field_simp
        linear_combination (-1 : ℝ) * hss
      have e4 : 1 / Real.log x = x * (8 / Real.log x ^ 3) * (Real.log x ^ 2 / x) / 8 := by
        field_simp
      rw [e3, e4]; ring
    rw [e, e2]
    have hq : 0 ≤ Real.log x ^ 2 / x := by positivity
    constructor <;> nlinarith
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx h0
    have hlx := lg_pos (show (2:ℝ) ≤ x by linarith)
    have : 0 < x / Real.log x ^ 2 := by have : (0:ℝ) < x := by linarith
                                        positivity
    linarith

end OMA.A053182H3

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := by
  unfold OMA.R_oeis_a053182_R1.H3
  exact OMA.A053182H3.H3'
