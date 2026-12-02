import OMAStatements.S_mo_221383
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial

open MeasureTheory
open OMA.S_mo_221383

namespace OMA.Mo221383Proof

private lemma position_hasDerivAt {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (position u) (u t) t :=
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
    hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

private lemma position_affine (a b t : ℝ) :
    position (affineControl a b) t = b * t + a * (t * (1 - t)) := by
  have hd (s : ℝ) :
      HasDerivAt (fun z : ℝ => b * z + a * (z * (1 - z))) (affineControl a b s) s := by
    have hsub := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have h := ((hasDerivAt_id s).const_mul b).add (((hasDerivAt_id s).mul hsub).const_mul a)
    apply h.congr_deriv
    simp only [affineControl, Pi.sub_apply, id_eq]
    ring
  have hc : Continuous (affineControl a b) :=
    continuous_const.add (continuous_const.mul
      (continuous_const.sub (continuous_const.mul continuous_id)))
  rw [position, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)]
  simp

/-- The deformation of the position is a multiple of the nonnegative function
    `s * (1 - s)` on the unit interval. The integral of its cube is positive. -/
private lemma altitude_affine_cubic (x0 b : ℝ) :
    ∃ c3 c2 c1 c0 : ℝ, 0 < c3 ∧ ∀ a : ℝ,
      (∫ s in (0 : ℝ)..1, climb (x0 + position (affineControl a b) s)) =
        c3 * a ^ 3 + c2 * a ^ 2 + c1 * a + c0 := by
  let base (s : ℝ) := x0 + b * s
  let bend (s : ℝ) := s * (1 - s)
  let c3 (s : ℝ) := bend s ^ 3
  let c2 (s : ℝ) := (1 + 3 * base s) * bend s ^ 2
  let c1 (s : ℝ) := (2 * base s + 3 * base s ^ 2) * bend s
  let c0 (s : ℝ) := climb (base s)
  have hbase : Continuous base := continuous_const.add (continuous_const.mul continuous_id)
  have hbend : Continuous bend := continuous_id.mul (continuous_const.sub continuous_id)
  have hc3 : Continuous c3 := hbend.pow 3
  have hc2 : Continuous c2 :=
    (continuous_const.add (continuous_const.mul hbase)).mul (hbend.pow 2)
  have hc1 : Continuous c1 :=
    ((continuous_const.mul hbase).add (continuous_const.mul (hbase.pow 2))).mul hbend
  have hc0 : Continuous c0 := (hbase.pow 2).add (hbase.pow 3)
  refine ⟨∫ s in 0..1, c3 s, ∫ s in 0..1, c2 s, ∫ s in 0..1, c1 s, ∫ s in 0..1, c0 s, ?_, ?_⟩
  · refine intervalIntegral.integral_pos zero_lt_one hc3.continuousOn ?_ ?_
    · intro s hs
      exact pow_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)) _
    · exact ⟨1 / 2, by norm_num [Set.mem_Icc], by norm_num [c3, bend]⟩
  · intro a
    have hexpand (s : ℝ) :
        climb (x0 + position (affineControl a b) s) =
          a ^ 3 * c3 s + a ^ 2 * c2 s + a * c1 s + c0 s := by
      rw [position_affine]
      dsimp [c3, c2, c1, c0, base, bend, climb]
      ring
    simp only [hexpand]
    have h3 := (hc3.const_mul (a ^ 3)).intervalIntegrable (μ := volume) 0 1
    have h2 := (hc2.const_mul (a ^ 2)).intervalIntegrable (μ := volume) 0 1
    have h1 := (hc1.const_mul a).intervalIntegrable (μ := volume) 0 1
    rw [intervalIntegral.integral_add ((h3.add h2).add h1) (hc0.intervalIntegrable 0 1),
      intervalIntegral.integral_add (h3.add h2) h1, intervalIntegral.integral_add h3 h2]
    simp only [intervalIntegral.integral_const_mul]
    ring

open Filter Polynomial in
private lemma cubic_surjective (c3 c2 c1 c0 : ℝ) (hc3 : 0 < c3) :
    Function.Surjective (fun a : ℝ => c3 * a ^ 3 + c2 * a ^ 2 + c1 * a + c0) := by
  let p : ℝ[X] := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hdeg : p.natDegree = 3 := natDegree_cubic hc3.ne'
  have hlc : p.leadingCoeff = c3 := leadingCoeff_cubic hc3.ne'
  have hlead : Tendsto (fun a : ℝ => c3 * a ^ 3) atTop atTop :=
    tendsto_const_mul_pow_atTop (by norm_num) hc3
  have htop : Tendsto p.eval atTop atTop := by
    apply p.isEquivalent_atTop_lead.symm.tendsto_atTop
    simpa only [hdeg, hlc] using hlead
  have hneg : Tendsto (fun a : ℝ => c3 * a ^ 3) atBot atBot := by
    convert tendsto_neg_atTop_atBot.comp (hlead.comp tendsto_neg_atBot_atTop) using 1
    funext a
    simp only [Function.comp_apply]
    ring
  have hbot : Tendsto p.eval atBot atBot := by
    apply p.isEquivalent_atBot_lead.symm.tendsto_atBot
    simpa only [hdeg, hlc] using hneg
  simpa [p] using p.continuous.surjective htop hbot

private lemma zero_value :
    objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2 = 1 / 2 := by
  norm_num [endpoint, altitude, position, climb, objective]

end OMA.Mo221383Proof

open OMA.Mo221383Proof

theorem OMA.solution : type_of% @OMA.S_mo_221383.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, zero_value, ?_⟩
  · intro A B _ _ F J u hF hlocal
    exact Filter.mem_of_superset (hF _ hlocal) (by
      rintro _ ⟨v, hv, rfl⟩
      exact hv)
  · intro u hu t
    have hp : Continuous (position u) :=
      continuous_iff_continuousAt.2 fun s => (position_hasDerivAt hu s).continuousAt
    have hc : Continuous (fun s => climb (position u s)) := (hp.pow 2).add (hp.pow 3)
    exact ⟨position_hasDerivAt hu t,
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt⟩
  · intro x0 y0 X Y
    obtain ⟨c3, c2, c1, c0, hc3, hpoly⟩ := altitude_affine_cubic x0 (X - x0)
    obtain ⟨a, ha⟩ := cubic_surjective c3 c2 c1 c0 hc3 (Y - y0)
    dsimp only at ha
    refine ⟨a, X - x0, Prod.ext ?_ ?_⟩
    · dsimp [endpointFrom]
      rw [position_affine]
      ring
    · dsimp [endpointFrom]
      rw [hpoly, ha]
      ring
  · intro x y
    have hden : 0 < 1 + x ^ 2 + (y + 1) ^ 2 := by positivity
    unfold objective
    refine ⟨(div_le_iff₀ hden).2 (by nlinarith), ?_⟩
    constructor
    · intro h
      have hsum : x ^ 2 + (y + 1) ^ 2 = 0 := by
        have hd := (div_eq_iff hden.ne').1 h
        linarith
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg (y + 1)]
      have hy : (y + 1) ^ 2 = 0 := by nlinarith [sq_nonneg x]
      have hy0 : y + 1 = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
      exact ⟨mul_self_eq_zero.mp (by simpa only [pow_two] using hx), by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro x y r h hr0 hr1
    have hdist : 0 < x ^ 2 + (y + 1) ^ 2 := by
      by_cases hx : x = 0
      · have hy : y + 1 ≠ 0 := fun hy => h ⟨hx, by linarith⟩
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    have hr2 : 0 < 1 - r ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hr1) (show 0 < 1 + r by linarith)]
    unfold objective
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_pos hr2 hdist]
  · intro u hu h
    rw [zero_value]
    have hposition (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : -1 ≤ position u s := by
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.1
        (f := fun _ => (-1 : ℝ)) (continuous_const.intervalIntegrable 0 s)
        (hu.intervalIntegrable 0 s) (fun t ht => h t ⟨ht.1, ht.2.trans hs.2⟩)
      simp [intervalIntegral.integral_const] at hmono
      unfold position
      linarith [hs.2]
    have hy : 0 ≤ altitude u 1 := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro s hs
      have hfactor : 0 ≤ position u s + 1 := by linarith [hposition s hs]
      unfold climb
      nlinarith only [mul_nonneg (sq_nonneg (position u s)) hfactor]
    change 1 / (1 + position u 1 ^ 2 + (altitude u 1 + 1) ^ 2) ≤ 1 / 2
    exact one_div_le_one_div_of_le (by norm_num)
      (by nlinarith only [sq_nonneg (position u 1), sq_nonneg (altitude u 1), hy])
