import OMAStatements.S_mo_259475
import Mathlib

namespace OMA.P_mo_259475

open S_mo_259475 Filter
open scoped BigOperators Topology

private lemma dot_sub_smul {V : Type*} [Fintype V] (a x y : V → ℝ) (r : ℝ) :
    dot a (fun j => x j - r * y j) = dot a x - r * dot a y := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma dot_smul {V : Type*} [Fintype V] (a x : V → ℝ) (r : ℝ) :
    dot a (fun j => r * x j) = r * dot a x := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma dot_sub {V : Type*} [Fintype V] (a x y : V → ℝ) :
    dot a (fun j => x j - y j) = dot a x - dot a y := by
  simpa only [one_mul] using dot_sub_smul a x y 1

private lemma optimum_feasible {V : Type*} [Fintype V] {a : V → ℝ}
    (z : V → ℝ) (b : ℝ) (ha : 0 < dot a a) : dot a (optimum a z b) = b := by
  change dot a (fun j => z j - projectFactor a z b * a j) = b
  rw [dot_sub_smul, projectFactor, div_mul_cancel₀ _ ha.ne']
  ring

private lemma optimum_stationary {V : Type*} [Fintype V]
    (q : ℝ) (a z : V → ℝ) (b : ℝ) (j : V) :
    q * (optimum a z b j - z j) + optimalMultiplier q a z b * a j = 0 := by
  unfold optimum optimalMultiplier
  ring

private lemma optimum_pythagorean {V : Type*} [Fintype V] {a : V → ℝ}
    (z : V → ℝ) (b : ℝ) (ha : 0 < dot a a) (x : V → ℝ) (hx : dot a x = b) :
    (∑ j, (x j - z j) ^ 2) =
      (∑ j, (optimum a z b j - z j) ^ 2) + ∑ j, (x j - optimum a z b j) ^ 2 := by
  have horth : ∑ j, a j * (x j - optimum a z b j) = 0 := by
    change dot a (fun j => x j - optimum a z b j) = 0
    rw [dot_sub, hx, optimum_feasible z b ha, sub_self]
  calc
    (∑ j, (x j - z j) ^ 2) =
        ∑ j, ((optimum a z b j - z j) ^ 2 + (x j - optimum a z b j) ^ 2 -
          (2 * projectFactor a z b) * (a j * (x j - optimum a z b j))) := by
            apply Finset.sum_congr rfl
            intro j _
            unfold optimum
            ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth,
        mul_zero, sub_zero]

private lemma tendsto_zero_of_step {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hstep : ∀ n, f (n + 1) = r * f n) : Tendsto f atTop (𝓝 0) := by
  have hpow (n : ℕ) : f n = r ^ n * f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih, pow_succ', mul_assoc]
  simpa only [zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (f 0)).congr
      (fun n => (hpow n).symm)

/-- The centered residual, accumulated residual and multiplier have three scalar modes. -/
private lemma residual_tendsto_zero (e s w : ℕ → ℝ)
    (he : ∀ n, e (n + 1) = (1 / 2) * e n - w n)
    (hs : ∀ n, s (n + 1) = s n + e n)
    (hw : ∀ n, w (n + 1) = (1 / 2) * e n + (1 / 4) * s n - (5 / 12) * w n) :
    Tendsto e atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) := by
  let modeHalf (n : ℕ) := w n - (11 / 12) * e n - (1 / 2) * s n
  let modeThird (n : ℕ) := w n - (3 / 4) * e n - (3 / 8) * s n
  let modeQuarter (n : ℕ) := w n - (2 / 3) * e n - (1 / 3) * s n
  have hHalf : Tendsto modeHalf atTop (𝓝 0) :=
    tendsto_zero_of_step (r := 1 / 2) (by norm_num) (by norm_num) fun n => by
      simp only [modeHalf, he n, hs n, hw n]
      ring
  have hThird : Tendsto modeThird atTop (𝓝 0) :=
    tendsto_zero_of_step (r := 1 / 3) (by norm_num) (by norm_num) fun n => by
      simp only [modeThird, he n, hs n, hw n]
      ring
  have hQuarter : Tendsto modeQuarter atTop (𝓝 0) :=
    tendsto_zero_of_step (r := 1 / 4) (by norm_num) (by norm_num) fun n => by
      simp only [modeQuarter, he n, hs n, hw n]
      ring
  constructor
  · have hreconstruct (n : ℕ) : 12 * modeHalf n - 48 * modeThird n + 36 * modeQuarter n = e n := by
      dsimp only [modeHalf, modeThird, modeQuarter]
      ring
    simpa only [mul_zero, sub_zero, add_zero] using
      (((hHalf.const_mul 12).sub (hThird.const_mul 48)).add
        (hQuarter.const_mul 36)).congr hreconstruct
  · have hreconstruct (n : ℕ) : 9 * modeQuarter n - 8 * modeThird n = w n := by
      dsimp only [modeQuarter, modeThird]
      ring
    simpa only [mul_zero, sub_zero] using
      ((hQuarter.const_mul 9).sub (hThird.const_mul 8)).congr hreconstruct

private lemma run_converges {V : Type*} [Fintype V] (q : ℝ) (a z : V → ℝ) (b : ℝ)
    (hq : 0 < q) (ha : 0 < dot a a) (hscale : 0 < scale q a) (u : State V) :
    (∀ j, Tendsto (fun n => (run q a z b u n).point j) atTop (𝓝 (optimum a z b j))) ∧
      Tendsto (fun n => (run q a z b u n).multiplier) atTop
        (𝓝 (optimalMultiplier q a z b)) := by
  have hstep : stepSize q * q = 1 / 2 := by
    unfold stepSize
    field_simp [hq.ne']
  have hproportional : scale q a * proportional q a = 17 / 24 := by
    rw [mul_comm, proportional, div_mul_cancel₀ _ hscale.ne']
  have hintegral : scale q a * integralGain q a = 1 / 4 := by
    rw [mul_comm, integralGain, div_mul_cancel₀ _ hscale.ne']
  have hderivative : scale q a * derivative q a = 5 / 12 := by
    rw [mul_comm, derivative, div_mul_cancel₀ _ hscale.ne']
  let trajectory := run q a z b u
  let err (n : ℕ) (j : V) := (trajectory n).point j - optimum a z b j
  let e (n : ℕ) := dot a (trajectory n).point - b
  let s (n : ℕ) := (trajectory n).accumulated - 4 * scale q a * optimalMultiplier q a z b
  let w (n : ℕ) := scale q a * ((trajectory n).multiplier - optimalMultiplier q a z b)
  have hpoint (n : ℕ) (j : V) :
      err (n + 1) j = (1 / 2) * err n j -
        stepSize q * ((trajectory n).multiplier - optimalMultiplier q a z b) * a j := by
    have hgradient :
        q * ((trajectory n).point j - z j) + (trajectory n).multiplier * a j =
          q * err n j + ((trajectory n).multiplier - optimalMultiplier q a z b) * a j := by
      dsimp only [err]
      linear_combination optimum_stationary q a z b j
    calc
      err (n + 1) j =
          (trajectory n).point j -
            stepSize q * (q * ((trajectory n).point j - z j) + (trajectory n).multiplier * a j) -
            optimum a z b j := rfl
      _ = _ := by
        rw [hgradient]
        dsimp only [err]
        linear_combination - ((trajectory n).point j - optimum a z b j) * hstep
  have hdot (n : ℕ) : dot a (err n) = e n := by
    dsimp only [err, e]
    rw [dot_sub, optimum_feasible z b ha]
  have he (n : ℕ) : e (n + 1) = (1 / 2) * e n - w n := by
    calc
      e (n + 1) = dot a (err (n + 1)) := (hdot (n + 1)).symm
      _ = dot a (fun j => (1 / 2) * err n j -
            (stepSize q * ((trajectory n).multiplier - optimalMultiplier q a z b)) * a j) :=
        congrArg (dot a) (funext (hpoint n))
      _ = _ := by
        rw [dot_sub_smul, dot_smul, hdot]
        dsimp only [w, scale]
        ring
  have hs (n : ℕ) : s (n + 1) = s n + e n := by
    have hacc : (trajectory (n + 1)).accumulated = (trajectory n).accumulated + e n := rfl
    dsimp only [s]
    rw [hacc]
    ring
  have hmultiplier (n : ℕ) : (trajectory (n + 1)).multiplier =
      proportional q a * e n + integralGain q a * (trajectory n).accumulated +
        derivative q a * (e (n + 1) - e n) := by
    have heChange : dot a (trajectory (n + 1)).point - dot a (trajectory n).point =
        e (n + 1) - e n := by
      dsimp only [e]
      ring
    rw [← heChange]
    rfl
  have hw (n : ℕ) : w (n + 1) = (1 / 2) * e n + (1 / 4) * s n - (5 / 12) * w n := by
    calc
      w (n + 1) = (scale q a * proportional q a) * e n +
          (scale q a * integralGain q a) * (trajectory n).accumulated +
          (scale q a * derivative q a) * (e (n + 1) - e n) -
          scale q a * optimalMultiplier q a z b := by
        dsimp only [w]
        rw [hmultiplier]
        ring
      _ = _ := by
        rw [hproportional, hintegral, hderivative, he]
        dsimp only [s]
        ring
  obtain ⟨heZero, hwZero⟩ := residual_tendsto_zero e s w he hs hw
  -- Removing the component along the normal leaves a point error that halves at every step.
  let orthogonal (n : ℕ) (j : V) := err n j - (e n / dot a a) * a j
  have hscaled (n : ℕ) :
      w n / dot a a = stepSize q * ((trajectory n).multiplier - optimalMultiplier q a z b) := by
    dsimp only [w, scale]
    rw [mul_right_comm, mul_div_cancel_right₀ _ ha.ne']
  have horthogonal (j : V) : Tendsto (fun n => orthogonal n j) atTop (𝓝 0) :=
    tendsto_zero_of_step (r := 1 / 2) (by norm_num) (by norm_num) fun n => by
      dsimp only [orthogonal]
      rw [hpoint, he, sub_div, mul_div_assoc, hscaled]
      ring
  constructor
  · intro j
    have hreconstruct (n : ℕ) :
        orthogonal n j + (e n / dot a a) * a j + optimum a z b j = (trajectory n).point j := by
      dsimp only [orthogonal, err]
      ring
    simpa only [zero_div, zero_mul, add_zero, zero_add] using
      (((horthogonal j).add ((heZero.div_const (dot a a)).mul_const (a j))).add_const
        (optimum a z b j)).congr hreconstruct
  · have hreconstruct (n : ℕ) :
        w n / scale q a + optimalMultiplier q a z b = (trajectory n).multiplier := by
      dsimp only [w]
      rw [mul_comm, mul_div_cancel_right₀ _ hscale.ne', sub_add_cancel]
    simpa only [zero_div, zero_add] using
      ((hwZero.div_const (scale q a)).add_const (optimalMultiplier q a z b)).congr hreconstruct

end OMA.P_mo_259475

open OMA.S_mo_259475 OMA.P_mo_259475 in
theorem OMA.solution : type_of% @OMA.S_mo_259475.main := by
  intro V _ q a z b hq ha
  have hscale : 0 < scale q a := mul_pos (one_div_pos.mpr (mul_pos (by norm_num) hq)) ha
  exact ⟨div_pos (by norm_num) hscale, div_pos (by norm_num) hscale,
    div_pos (by norm_num) hscale, optimum_feasible z b ha, optimum_stationary q a z b,
    optimum_pythagorean z b ha, run_converges q a z b hq ha hscale⟩
