import OMAStatements.S_mo_429112
import Mathlib

/-!
Characterization, existence, and uniqueness of the least-perimeter enclosing
ellipse of a noncollinear triangle via positive-definite matrix reparametrization
and convex separation.
-/

namespace OMA.S_mo_429112_Proof

open OMA.S_mo_429112 MeasureTheory Set Filter Topology

noncomputable section

section Section1

lemma speed_sq {a b t : ℝ} :
    speed a b t ^ 2 = (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2 := by
  unfold speed
  exact Real.sq_sqrt (by positivity)

lemma speed_comm_cos_sin {a b t : ℝ} :
    speed a b (Real.pi / 2 - t) = speed b a t := by
  unfold speed
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring_nf

lemma speed_ge_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    min a b ≤ speed a b t := by
  unfold speed
  apply Real.le_sqrt_of_sq_le
  have hm : 0 ≤ min a b := le_min ha.le hb.le
  have h1 : (min a b) ^ 2 ≤ a ^ 2 := by
    have : min a b ≤ a := min_le_left a b
    nlinarith
  have h2 : (min a b) ^ 2 ≤ b ^ 2 := by
    have : min a b ≤ b := min_le_right a b
    nlinarith
  have hc : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hs : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith

lemma speed_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < speed a b t :=
  lt_of_lt_of_le (lt_min ha hb) (speed_ge_min ha hb t)

lemma speed_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    speed a b t ≤ max a b := by
  unfold speed
  rw [Real.sqrt_le_iff]
  refine ⟨le_max_of_le_left ha, ?_⟩
  have h1 : a ^ 2 ≤ (max a b) ^ 2 := by
    have : a ≤ max a b := le_max_left a b
    nlinarith
  have h2 : b ^ 2 ≤ (max a b) ^ 2 := by
    have : b ≤ max a b := le_max_right a b
    nlinarith
  have hc : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hs : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith

lemma speed_continuous (a b : ℝ) : Continuous (speed a b) := by
  unfold speed
  fun_prop

lemma perimeter_comm (a b : ℝ) : perimeter a b = perimeter b a := by
  unfold perimeter
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

lemma perimeter_scale {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    perimeter (c * a) (c * b) = c * perimeter a b := by
  unfold perimeter speed
  have hs : ∀ u v t : ℝ,
      Real.sqrt ((c * u * Real.cos t) ^ 2 + (c * v * Real.sin t) ^ 2) =
      c * Real.sqrt ((u * Real.cos t) ^ 2 + (v * Real.sin t) ^ 2) := by
    intro u v t
    have hpoly : (c * u * Real.cos t) ^ 2 + (c * v * Real.sin t) ^ 2 =
        c ^ 2 * ((u * Real.cos t) ^ 2 + (v * Real.sin t) ^ 2) := by ring
    rw [hpoly, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have heq : (fun t => Real.sqrt ((c * a * Real.cos t) ^ 2 + (c * b * Real.sin t) ^ 2) +
        Real.sqrt ((c * b * Real.cos t) ^ 2 + (c * a * Real.sin t) ^ 2)) =
      (fun t => c * (Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2) +
        Real.sqrt ((b * Real.cos t) ^ 2 + (a * Real.sin t) ^ 2))) := by
    ext t
    rw [hs a b t, hs b a t]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

lemma perimeter_ge_four_mul {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) :
    4 * a ≤ perimeter a b := by
  unfold perimeter
  have hmono : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
      a * Real.cos t + a * Real.sin t ≤ speed a b t + speed b a t := by
    intro t ht
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have h1 : a * Real.cos t ≤ speed a b t := by
      unfold speed
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (b * Real.sin t)]
    have h2 : a * Real.sin t ≤ speed b a t := by
      unfold speed
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (b * Real.cos t)]
    linarith
  have hi1 : IntervalIntegrable (fun t => a * Real.cos t + a * Real.sin t) volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  have hi2 : IntervalIntegrable (fun t => speed a b t + speed b a t) volume 0 (Real.pi / 2) :=
    ((speed_continuous a b).add (speed_continuous b a)).intervalIntegrable 0 (Real.pi / 2)
  have hint := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi1 hi2 hmono
  have heval : ∫ t in (0 : ℝ)..(Real.pi / 2), (a * Real.cos t + a * Real.sin t) = 2 * a := by
    have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2), a * Real.cos t = a := by
      rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
        sub_zero, mul_one]
    have h2 : ∫ t in (0 : ℝ)..(Real.pi / 2), a * Real.sin t = a := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_two,
        sub_zero, mul_one]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2]
    ring
  linarith

lemma axisSlope_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < axisSlope a b := by
  unfold axisSlope
  let M := max a b
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_left a b)
  have hcont : Continuous (fun t =>
      a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) := by
    apply Continuous.add
    · exact (by fun_prop : Continuous (fun t => a * Real.cos t ^ 2)).div (speed_continuous a b)
        (fun t => (speed_pos ha hb t).ne')
    · exact (by fun_prop : Continuous (fun t => a * Real.sin t ^ 2)).div (speed_continuous b a)
        (fun t => (speed_pos hb ha t).ne')
  have hlower : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
      a / M ≤ a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t := by
    intro t _
    have hs1 : 0 < speed a b t := speed_pos ha hb t
    have hs2 : 0 < speed b a t := speed_pos hb ha t
    have hl1 : speed a b t ≤ M := speed_le_max ha.le hb.le t
    have hl2 : speed b a t ≤ M := by simpa only [max_comm] using speed_le_max hb.le ha.le t
    have h1 : a * Real.cos t ^ 2 / M ≤ a * Real.cos t ^ 2 / speed a b t := by
      gcongr
    have h2 : a * Real.sin t ^ 2 / M ≤ a * Real.sin t ^ 2 / speed b a t := by
      gcongr
    have hsum : a * Real.cos t ^ 2 / M + a * Real.sin t ^ 2 / M = a / M := by
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      calc a * Real.cos t ^ 2 / M + a * Real.sin t ^ 2 / M
        _ = a * (Real.cos t ^ 2 + Real.sin t ^ 2) / M := by ring
        _ = a / M := by rw [hsc, mul_one]
    linarith
  have hi1 : IntervalIntegrable (fun _ : ℝ => a / M) volume 0 (Real.pi / 2) :=
    continuous_const.intervalIntegrable 0 (Real.pi / 2)
  have hi2 : IntervalIntegrable _ volume 0 (Real.pi / 2) :=
    hcont.intervalIntegrable 0 (Real.pi / 2)
  have hint := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi1 hi2 hlower
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hpos : 0 < 2 * (Real.pi / 2 * (a / M)) := by positivity
  linarith

lemma speed_sub_linear_bound {a b a₁ b₁ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    0 ≤ (speed a₁ b₁ t - speed a b t) -
        (a * Real.cos t ^ 2 / speed a b t * (a₁ - a) +
          b * Real.sin t ^ 2 / speed a b t * (b₁ - b)) ∧
    (speed a₁ b₁ t - speed a b t) -
        (a * Real.cos t ^ 2 / speed a b t * (a₁ - a) +
          b * Real.sin t ^ 2 / speed a b t * (b₁ - b)) ≤
      ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / (2 * min a b) := by
  set s := speed a b t
  set s₁ := speed a₁ b₁ t
  set c := Real.cos t
  set d := Real.sin t
  have hs : 0 < s := speed_pos ha hb t
  have hs₁ : 0 < s₁ := speed_pos ha₁ hb₁ t
  have hs_sq : s ^ 2 = a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 := by
    simpa [s, c, d, mul_pow] using speed_sq (a := a) (b := b) (t := t)
  have hs₁_sq : s₁ ^ 2 = a₁ ^ 2 * c ^ 2 + b₁ ^ 2 * d ^ 2 := by
    simpa [s₁, c, d, mul_pow] using speed_sq (a := a₁) (b := b₁) (t := t)
  have hid : (s₁ - s) - (a * c ^ 2 / s * (a₁ - a) + b * d ^ 2 / s * (b₁ - b)) =
      ((a₁ - a) ^ 2 * c ^ 2 + (b₁ - b) ^ 2 * d ^ 2 - (s₁ - s) ^ 2) / (2 * s) := by
    field_simp [hs.ne']
    nlinarith [hs_sq, hs₁_sq]
  have hnum_nonneg : 0 ≤ (a₁ - a) ^ 2 * c ^ 2 + (b₁ - b) ^ 2 * d ^ 2 - (s₁ - s) ^ 2 := by
    have hprod_sq : (a₁ * a * c ^ 2 + b₁ * b * d ^ 2) ^ 2 ≤ (s₁ * s) ^ 2 := by
      have hdiff : (s₁ * s) ^ 2 - (a₁ * a * c ^ 2 + b₁ * b * d ^ 2) ^ 2 =
          (a₁ * b - b₁ * a) ^ 2 * c ^ 2 * d ^ 2 := by
        nlinarith [hs_sq, hs₁_sq]
      have : 0 ≤ (a₁ * b - b₁ * a) ^ 2 * c ^ 2 * d ^ 2 := by positivity
      linarith
    have hprod : a₁ * a * c ^ 2 + b₁ * b * d ^ 2 ≤ s₁ * s :=
      (abs_le_of_sq_le_sq' hprod_sq (mul_nonneg hs₁.le hs.le)).2
    nlinarith [hs_sq, hs₁_sq, hprod]
  rw [hid]
  refine ⟨div_nonneg hnum_nonneg (by positivity), ?_⟩
  have hnum_upper : (a₁ - a) ^ 2 * c ^ 2 + (b₁ - b) ^ 2 * d ^ 2 - (s₁ - s) ^ 2 ≤
      (a₁ - a) ^ 2 + (b₁ - b) ^ 2 := by
    have hc1 : c ^ 2 ≤ 1 := Real.cos_sq_le_one t
    have hd1 : d ^ 2 ≤ 1 := Real.sin_sq_le_one t
    nlinarith [sq_nonneg (a₁ - a), sq_nonneg (b₁ - b), sq_nonneg (s₁ - s)]
  have hm_pos : 0 < 2 * min a b := by positivity
  have hm_le : 2 * min a b ≤ 2 * s := by linarith [speed_ge_min ha hb t]
  calc ((a₁ - a) ^ 2 * c ^ 2 + (b₁ - b) ^ 2 * d ^ 2 - (s₁ - s) ^ 2) / (2 * s)
    _ ≤ ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / (2 * s) := div_le_div_of_nonneg_right hnum_upper (by positivity)
    _ ≤ ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / (2 * min a b) :=
      div_le_div_of_nonneg_left (by positivity) hm_pos hm_le

lemma perimeter_sub_linear_bound {a b a₁ b₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    0 ≤ (perimeter a₁ b₁ - perimeter a b) -
        (axisSlope a b * (a₁ - a) + axisSlope b a * (b₁ - b)) ∧
    (perimeter a₁ b₁ - perimeter a b) -
        (axisSlope a b * (a₁ - a) + axisSlope b a * (b₁ - b)) ≤
      Real.pi * ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b := by
  let err : ℝ → ℝ := fun t =>
    ((speed a₁ b₁ t - speed a b t) -
      (a * Real.cos t ^ 2 / speed a b t * (a₁ - a) +
        b * Real.sin t ^ 2 / speed a b t * (b₁ - b))) +
    ((speed b₁ a₁ t - speed b a t) -
      (b * Real.cos t ^ 2 / speed b a t * (b₁ - b) +
        a * Real.sin t ^ 2 / speed b a t * (a₁ - a)))
  have herr_cont : Continuous err := by
    dsimp only [err]
    have h1 := speed_continuous a₁ b₁
    have h2 := speed_continuous a b
    have h3 := speed_continuous b₁ a₁
    have h4 := speed_continuous b a
    refine Continuous.add ?_ ?_
    · refine (h1.sub h2).sub ?_
      refine Continuous.add ?_ ?_
      · exact ((by fun_prop : Continuous (fun t => a * Real.cos t ^ 2)).div h2
          (fun t => (speed_pos ha hb t).ne')).mul continuous_const
      · exact ((by fun_prop : Continuous (fun t => b * Real.sin t ^ 2)).div h2
          (fun t => (speed_pos ha hb t).ne')).mul continuous_const
    · refine (h3.sub h4).sub ?_
      refine Continuous.add ?_ ?_
      · exact ((by fun_prop : Continuous (fun t => b * Real.cos t ^ 2)).div h4
          (fun t => (speed_pos hb ha t).ne')).mul continuous_const
      · exact ((by fun_prop : Continuous (fun t => a * Real.sin t ^ 2)).div h4
          (fun t => (speed_pos hb ha t).ne')).mul continuous_const
  have herr_bounds : ∀ t : ℝ,
      0 ≤ err t ∧ err t ≤ ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b := by
    intro t
    have b1 := speed_sub_linear_bound ha hb ha₁ hb₁ (t := t)
    have b2 := speed_sub_linear_bound hb ha hb₁ ha₁ (t := t)
    have hmin : min b a = min a b := min_comm b a
    rw [hmin] at b2
    have hring : ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / (2 * min a b) +
        ((b₁ - b) ^ 2 + (a₁ - a) ^ 2) / (2 * min a b) =
        ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b := by ring
    dsimp only [err]
    constructor
    · linarith
    · linarith
  have heq : (perimeter a₁ b₁ - perimeter a b) -
      (axisSlope a b * (a₁ - a) + axisSlope b a * (b₁ - b)) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), err t := by
    unfold perimeter axisSlope
    have hci1 : IntervalIntegrable (fun t => speed a₁ b₁ t + speed b₁ a₁ t) volume 0 (Real.pi / 2) :=
      ((speed_continuous a₁ b₁).add (speed_continuous b₁ a₁)).intervalIntegrable _ _
    have hci2 : IntervalIntegrable (fun t => speed a b t + speed b a t) volume 0 (Real.pi / 2) :=
      ((speed_continuous a b).add (speed_continuous b a)).intervalIntegrable _ _
    have hci3 : IntervalIntegrable (fun t =>
        a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) volume 0 (Real.pi / 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((by fun_prop : Continuous (fun t => a * Real.cos t ^ 2)).div (speed_continuous a b)
        (fun t => (speed_pos ha hb t).ne')).add
        ((by fun_prop : Continuous (fun t => a * Real.sin t ^ 2)).div (speed_continuous b a)
          (fun t => (speed_pos hb ha t).ne'))
    have hci4 : IntervalIntegrable (fun t =>
        b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) volume 0 (Real.pi / 2) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((by fun_prop : Continuous (fun t => b * Real.cos t ^ 2)).div (speed_continuous b a)
        (fun t => (speed_pos hb ha t).ne')).add
        ((by fun_prop : Continuous (fun t => b * Real.sin t ^ 2)).div (speed_continuous a b)
          (fun t => (speed_pos ha hb t).ne'))
    have hmul3 : (2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t)) * (a₁ - a) =
        2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
          (a * Real.cos t ^ 2 / speed a b t + a * Real.sin t ^ 2 / speed b a t) * (a₁ - a) := by
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    have hmul4 : (2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t)) * (b₁ - b) =
        2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
          (b * Real.cos t ^ 2 / speed b a t + b * Real.sin t ^ 2 / speed a b t) * (b₁ - b) := by
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    rw [hmul3, hmul4, ← mul_sub, ← mul_add, ← mul_sub]
    congr 1
    rw [← intervalIntegral.integral_sub hci1 hci2,
        ← intervalIntegral.integral_add (hci3.mul_const (a₁ - a)) (hci4.mul_const (b₁ - b)),
        ← intervalIntegral.integral_sub (hci1.sub hci2)
          ((hci3.mul_const (a₁ - a)).add (hci4.mul_const (b₁ - b)))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [err]
    ring
  rw [heq]
  have hi0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 (Real.pi / 2) :=
    continuous_const.intervalIntegrable _ _
  have hierr : IntervalIntegrable err volume 0 (Real.pi / 2) :=
    herr_cont.intervalIntegrable _ _
  have hiup : IntervalIntegrable (fun _ : ℝ => ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b)
      volume 0 (Real.pi / 2) := continuous_const.intervalIntegrable _ _
  have hlo := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi0 hierr
    (fun t _ => (herr_bounds t).1)
  have hup := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hierr hiup
    (fun t _ => (herr_bounds t).2)
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hlo hup
  refine ⟨by linarith, ?_⟩
  calc 2 * ∫ t in (0 : ℝ)..(Real.pi / 2), err t
    _ ≤ 2 * (Real.pi / 2 * (((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b)) := by linarith
    _ = Real.pi * ((a₁ - a) ^ 2 + (b₁ - b) ^ 2) / min a b := by ring

lemma perimeter_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => perimeter p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ha : 0 < p.1 := hp.1
  have hb : 0 < p.2 := hp.2
  let M := |axisSlope p.1 p.2| + |axisSlope p.2 p.1| + 1
  have hM : 0 < M := by positivity
  let m := min p.1 p.2
  have hm : 0 < m := lt_min ha hb
  let δ := min (min (p.1 / 2) (p.2 / 2)) (min (ε / (2 * M)) (Real.sqrt (ε * m / (2 * Real.pi)) / 2))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun q hqmem hqdist => ?_⟩
  have hq1 : 0 < q.1 := hqmem.1
  have hq2 : 0 < q.2 := hqmem.2
  have hbnd := perimeter_sub_linear_bound ha hb hq1 hq2
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hqdist
  have hd1 : |q.1 - p.1| < δ := hqdist.1
  have hd2 : |q.2 - p.2| < δ := hqdist.2
  have hlin : |axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2)| < ε / 2 := by
    have h1 : |axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2)| ≤
        |axisSlope p.1 p.2| * |q.1 - p.1| + |axisSlope p.2 p.1| * |q.2 - p.2| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h2 : δ ≤ ε / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : |axisSlope p.1 p.2| * |q.1 - p.1| + |axisSlope p.2 p.1| * |q.2 - p.2| ≤
        (|axisSlope p.1 p.2| + |axisSlope p.2 p.1|) * δ := by
      have ha1 : |axisSlope p.1 p.2| * |q.1 - p.1| ≤ |axisSlope p.1 p.2| * δ := by gcongr
      have ha2 : |axisSlope p.2 p.1| * |q.2 - p.2| ≤ |axisSlope p.2 p.1| * δ := by gcongr
      linarith
    have h3' : (|axisSlope p.1 p.2| + |axisSlope p.2 p.1|) * δ < M * δ := by
      have hMgt : |axisSlope p.1 p.2| + |axisSlope p.2 p.1| < M := by dsimp [M]; linarith
      exact mul_lt_mul_of_pos_right hMgt hδ
    have h4 : M * δ ≤ ε / 2 := by
      calc M * δ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left h2 hM.le
        _ = ε / 2 := by field_simp [hM.ne']
    linarith [h1, h3, h3', h4]
  have hquad : Real.pi * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / min p.1 p.2 ≤ ε / 2 := by
    have hδr : δ ≤ Real.sqrt (ε * m / (2 * Real.pi)) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq1 : (q.1 - p.1) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (q.1 - p.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd1.le 2
    have hsq2 : (q.2 - p.2) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs (q.2 - p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd2.le 2
    have hδsq : δ ^ 2 ≤ ε * m / (8 * Real.pi) := by
      have hsqrt_sq : (Real.sqrt (ε * m / (2 * Real.pi))) ^ 2 = ε * m / (2 * Real.pi) :=
        Real.sq_sqrt (by positivity)
      have hsq_le : δ ^ 2 ≤ (Real.sqrt (ε * m / (2 * Real.pi)) / 2) ^ 2 :=
        pow_le_pow_left₀ hδ.le hδr 2
      have hring : (Real.sqrt (ε * m / (2 * Real.pi)) / 2) ^ 2 = ε * m / (8 * Real.pi) := by
        rw [div_pow, hsqrt_sq]; ring
      linarith
    calc Real.pi * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / m
      _ ≤ Real.pi * (2 * δ ^ 2) / m := by gcongr; linarith
      _ ≤ Real.pi * (2 * (ε * m / (8 * Real.pi))) / m := by gcongr
      _ = ε / 4 := by field_simp [Real.pi_pos.ne', hm.ne']; ring
      _ ≤ ε / 2 := by linarith
  have herr_abs : |(perimeter q.1 q.2 - perimeter p.1 p.2) -
      (axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2))| ≤ ε / 2 := by
    rw [abs_of_nonneg hbnd.1]
    exact hbnd.2.trans hquad
  rw [Real.dist_eq]
  have htri : |perimeter q.1 q.2 - perimeter p.1 p.2| ≤
      |(perimeter q.1 q.2 - perimeter p.1 p.2) -
        (axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2))| +
      |axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2)| := by
    have := abs_add_le ((perimeter q.1 q.2 - perimeter p.1 p.2) -
        (axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2)))
      (axisSlope p.1 p.2 * (q.1 - p.1) + axisSlope p.2 p.1 * (q.2 - p.2))
    simpa using this
  linarith

lemma hasDerivAt_perimeter_comp {α β : ℝ → ℝ} {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα0 : α 0 = a) (hβ0 : β 0 = b)
    (hα : HasDerivAt α a' 0) (hβ : HasDerivAt β b' 0) :
    HasDerivAt (fun s => perimeter (α s) (β s)) (axisSlope a b * a' + axisSlope b a * b') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  have hα_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < α s :=
    (hα.continuousAt.tendsto.eventually (by rw [hα0]; exact Ioi_mem_nhds ha)).filter_mono
      nhdsWithin_le_nhds
  have hβ_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < β s :=
    (hβ.continuousAt.tendsto.eventually (by rw [hβ0]; exact Ioi_mem_nhds hb)).filter_mono
      nhdsWithin_le_nhds
  have hα_slope : Tendsto (fun s => s⁻¹ * (α s - a)) (𝓝[≠] 0) (𝓝 a') := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hα
    simpa [hα0, smul_eq_mul] using hs
  have hβ_slope : Tendsto (fun s => s⁻¹ * (β s - b)) (𝓝[≠] 0) (𝓝 b') := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hβ
    simpa [hβ0, smul_eq_mul] using hs
  have hα_zero : Tendsto (fun s => α s - a) (𝓝[≠] 0) (𝓝 0) := by
    have := hα.continuousAt.continuousWithinAt.tendsto (s := {0}ᶜ)
    simpa [hα0] using this.sub_const a
  have hβ_zero : Tendsto (fun s => β s - b) (𝓝[≠] 0) (𝓝 0) := by
    have := hβ.continuousAt.continuousWithinAt.tendsto (s := {0}ᶜ)
    simpa [hβ0] using this.sub_const b
  have hlin : Tendsto (fun s => axisSlope a b * (s⁻¹ * (α s - a)) +
      axisSlope b a * (s⁻¹ * (β s - b))) (𝓝[≠] 0) (𝓝 (axisSlope a b * a' + axisSlope b a * b')) :=
    (hα_slope.const_mul _).add (hβ_slope.const_mul _)
  have herr_lim : Tendsto (fun s => Real.pi / min a b *
      ((α s - a) * (s⁻¹ * (α s - a)) + (β s - b) * (s⁻¹ * (β s - b)))) (𝓝[≠] 0) (𝓝 0) := by
    have h := ((hα_zero.mul hα_slope).add (hβ_zero.mul hβ_slope)).const_mul (Real.pi / min a b)
    simpa using h
  have hmain : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      dist (s⁻¹ • (perimeter (α s) (β s) - perimeter (α 0) (β 0)))
        (axisSlope a b * a' + axisSlope b a * b') ≤
      dist (axisSlope a b * (s⁻¹ * (α s - a)) + axisSlope b a * (s⁻¹ * (β s - b)))
        (axisSlope a b * a' + axisSlope b a * b') +
      |Real.pi / min a b * ((α s - a) * (s⁻¹ * (α s - a)) + (β s - b) * (s⁻¹ * (β s - b)))| := by
    filter_upwards [hα_pos, hβ_pos] with s hαs hβs
    have hbnd := perimeter_sub_linear_bound ha hb hαs hβs
    rw [hα0, hβ0, smul_eq_mul, Real.dist_eq, Real.dist_eq]
    have hdiff_eq : s⁻¹ * (perimeter (α s) (β s) - perimeter a b) -
        (axisSlope a b * a' + axisSlope b a * b') =
        (s⁻¹ * ((perimeter (α s) (β s) - perimeter a b) -
          (axisSlope a b * (α s - a) + axisSlope b a * (β s - b)))) +
        ((axisSlope a b * (s⁻¹ * (α s - a)) + axisSlope b a * (s⁻¹ * (β s - b))) -
          (axisSlope a b * a' + axisSlope b a * b')) := by ring
    have htri := abs_add_le
      (s⁻¹ * ((perimeter (α s) (β s) - perimeter a b) -
        (axisSlope a b * (α s - a) + axisSlope b a * (β s - b))))
      ((axisSlope a b * (s⁻¹ * (α s - a)) + axisSlope b a * (s⁻¹ * (β s - b))) -
        (axisSlope a b * a' + axisSlope b a * b'))
    rw [← hdiff_eq] at htri
    have herr_abs : |s⁻¹ * ((perimeter (α s) (β s) - perimeter a b) -
        (axisSlope a b * (α s - a) + axisSlope b a * (β s - b)))| ≤
        |Real.pi / min a b * ((α s - a) * (s⁻¹ * (α s - a)) +
          (β s - b) * (s⁻¹ * (β s - b)))| := by
      rw [abs_mul, abs_inv]
      have h1 : |((perimeter (α s) (β s) - perimeter a b) -
          (axisSlope a b * (α s - a) + axisSlope b a * (β s - b)))| =
          (perimeter (α s) (β s) - perimeter a b) -
          (axisSlope a b * (α s - a) + axisSlope b a * (β s - b)) := abs_of_nonneg hbnd.1
      rw [h1]
      have h2 : |s|⁻¹ * ((perimeter (α s) (β s) - perimeter a b) -
          (axisSlope a b * (α s - a) + axisSlope b a * (β s - b))) ≤
          |s|⁻¹ * (Real.pi * ((α s - a) ^ 2 + (β s - b) ^ 2) / min a b) :=
        mul_le_mul_of_nonneg_left hbnd.2 (by positivity)
      have hpos_m : 0 < min a b := lt_min ha hb
      have hEq : Real.pi / min a b * ((α s - a) * (s⁻¹ * (α s - a)) +
          (β s - b) * (s⁻¹ * (β s - b))) =
          s⁻¹ * (Real.pi * ((α s - a) ^ 2 + (β s - b) ^ 2) / min a b) := by ring
      have hnonneg : 0 ≤ Real.pi * ((α s - a) ^ 2 + (β s - b) ^ 2) / min a b := by positivity
      rw [hEq, abs_mul, abs_inv, abs_of_nonneg hnonneg]
      exact h2
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp hlin) (ε / 2) (by linarith)
  have h2 := (Metric.tendsto_nhds.mp herr_lim) (ε / 2) (by linarith)
  filter_upwards [hmain, h1, h2] with s hs_tri hs1 hs2
  rw [Real.dist_eq, sub_zero] at hs2
  linarith

def invPerim (x y : ℝ) : ℝ := perimeter (1 / x) (1 / y)

lemma invPerim_comm (x y : ℝ) : invPerim x y = invPerim y x :=
  perimeter_comm (1 / x) (1 / y)

lemma speed_inv_convex {x₀ y₀ x₁ y₁ l t : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    speed (1 / ((1 - l) * x₀ + l * x₁)) (1 / ((1 - l) * y₀ + l * y₁)) t ≤
      (1 - l) * speed (1 / x₀) (1 / y₀) t + l * speed (1 / x₁) (1 / y₁) t := by
  set x := (1 - l) * x₀ + l * x₁
  set y := (1 - l) * y₀ + l * y₁
  have hx : 0 < x := by
    rcases eq_or_lt_of_le hl0 with rfl | hl0'
    · simpa [x] using hx₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl1) hx₀.le) (mul_pos hl0' hx₁)
  have hy : 0 < y := by
    rcases eq_or_lt_of_le hl0 with rfl | hl0'
    · simpa [y] using hy₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl1) hy₀.le) (mul_pos hl0' hy₁)
  have hinv_x : 1 / x ≤ (1 - l) / x₀ + l / x₁ := by
    have hdiff : (1 - l) / x₀ + l / x₁ - 1 / x =
        l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) := by
      field_simp [hx₀.ne', hx₁.ne', hx.ne']
      dsimp [x]
      ring
    have hnn : 0 ≤ l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) :=
      div_nonneg (mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1)) (sq_nonneg _)) (by positivity)
    linarith
  have hinv_y : 1 / y ≤ (1 - l) / y₀ + l / y₁ := by
    have hdiff : (1 - l) / y₀ + l / y₁ - 1 / y =
        l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) := by
      field_simp [hy₀.ne', hy₁.ne', hy.ne']
      dsimp [y]
      ring
    have hnn : 0 ≤ l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) :=
      div_nonneg (mul_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hl1)) (sq_nonneg _)) (by positivity)
    linarith
  set c := |Real.cos t|
  set d := |Real.sin t|
  have hmink : ∀ u₀ v₀ u₁ v₁ : ℝ, 0 ≤ u₀ → 0 ≤ v₀ → 0 ≤ u₁ → 0 ≤ v₁ →
      Real.sqrt ((u₀ + u₁) ^ 2 + (v₀ + v₁) ^ 2) ≤
        Real.sqrt (u₀ ^ 2 + v₀ ^ 2) + Real.sqrt (u₁ ^ 2 + v₁ ^ 2) := by
    intro u₀ v₀ u₁ v₁ hu₀ hv₀ hu₁ hv₁
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq0 : Real.sqrt (u₀ ^ 2 + v₀ ^ 2) ^ 2 = u₀ ^ 2 + v₀ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq1 : Real.sqrt (u₁ ^ 2 + v₁ ^ 2) ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hcross_sq : (u₀ * u₁ + v₀ * v₁) ^ 2 ≤
        (Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sqrt (u₁ ^ 2 + v₁ ^ 2)) ^ 2 := by
      rw [mul_pow, hsq0, hsq1]
      nlinarith [sq_nonneg (u₀ * v₁ - v₀ * u₁)]
    have hcross : u₀ * u₁ + v₀ * v₁ ≤
        Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sqrt (u₁ ^ 2 + v₁ ^ 2) :=
      (abs_le_of_sq_le_sq' hcross_sq (by positivity)).2
    nlinarith [hsq0, hsq1, hcross]
  have h1 : speed (1 / x) (1 / y) t ≤
      speed ((1 - l) / x₀ + l / x₁) ((1 - l) / y₀ + l / y₁) t := by
    unfold speed
    apply Real.sqrt_le_sqrt
    have ha1 : 0 ≤ 1 / x := by positivity
    have hb1 : 0 ≤ 1 / y := by positivity
    have hcsq : (1 / x * Real.cos t) ^ 2 ≤ (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha1 hinv_x 2) (sq_nonneg _)
    have hssq : (1 / y * Real.sin t) ^ 2 ≤ (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb1 hinv_y 2) (sq_nonneg _)
    linarith
  have h2 : speed ((1 - l) / x₀ + l / x₁) ((1 - l) / y₀ + l / y₁) t ≤
      (1 - l) * speed (1 / x₀) (1 / y₀) t + l * speed (1 / x₁) (1 / y₁) t := by
    unfold speed
    have hcs : c ^ 2 = Real.cos t ^ 2 := sq_abs _
    have hds : d ^ 2 = Real.sin t ^ 2 := sq_abs _
    have hlhs : (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 +
        (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2 =
        (((1 - l) / x₀) * c + (l / x₁) * c) ^ 2 +
        (((1 - l) / y₀) * d + (l / y₁) * d) ^ 2 := by
      calc (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 +
          (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2
        _ = ((1 - l) / x₀ + l / x₁) ^ 2 * c ^ 2 + ((1 - l) / y₀ + l / y₁) ^ 2 * d ^ 2 := by
          rw [mul_pow, mul_pow, hcs, hds]
        _ = (((1 - l) / x₀) * c + (l / x₁) * c) ^ 2 +
            (((1 - l) / y₀) * d + (l / y₁) * d) ^ 2 := by ring
    have hr0 : (1 - l) * Real.sqrt ((1 / x₀ * Real.cos t) ^ 2 + (1 / y₀ * Real.sin t) ^ 2) =
        Real.sqrt (((1 - l) / x₀ * c) ^ 2 + ((1 - l) / y₀ * d) ^ 2) := by
      have hpoly : ((1 - l) / x₀ * c) ^ 2 + ((1 - l) / y₀ * d) ^ 2 =
          (1 - l) ^ 2 * ((1 / x₀ * Real.cos t) ^ 2 + (1 / y₀ * Real.sin t) ^ 2) := by
        calc ((1 - l) / x₀ * c) ^ 2 + ((1 - l) / y₀ * d) ^ 2
          _ = ((1 - l) / x₀) ^ 2 * c ^ 2 + ((1 - l) / y₀) ^ 2 * d ^ 2 := by rw [mul_pow, mul_pow]
          _ = ((1 - l) / x₀) ^ 2 * Real.cos t ^ 2 + ((1 - l) / y₀) ^ 2 * Real.sin t ^ 2 := by
            rw [hcs, hds]
          _ = (1 - l) ^ 2 * ((1 / x₀ * Real.cos t) ^ 2 + (1 / y₀ * Real.sin t) ^ 2) := by ring
      rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hl1)]
    have hr1 : l * Real.sqrt ((1 / x₁ * Real.cos t) ^ 2 + (1 / y₁ * Real.sin t) ^ 2) =
        Real.sqrt ((l / x₁ * c) ^ 2 + (l / y₁ * d) ^ 2) := by
      have hpoly : (l / x₁ * c) ^ 2 + (l / y₁ * d) ^ 2 =
          l ^ 2 * ((1 / x₁ * Real.cos t) ^ 2 + (1 / y₁ * Real.sin t) ^ 2) := by
        calc (l / x₁ * c) ^ 2 + (l / y₁ * d) ^ 2
          _ = (l / x₁) ^ 2 * c ^ 2 + (l / y₁) ^ 2 * d ^ 2 := by rw [mul_pow, mul_pow]
          _ = (l / x₁) ^ 2 * Real.cos t ^ 2 + (l / y₁) ^ 2 * Real.sin t ^ 2 := by rw [hcs, hds]
          _ = l ^ 2 * ((1 / x₁ * Real.cos t) ^ 2 + (1 / y₁ * Real.sin t) ^ 2) := by ring
      rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0]
    rw [hlhs, hr0, hr1]
    exact hmink _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  exact h1.trans h2

lemma invPerim_convex {x₀ y₀ x₁ y₁ l : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    invPerim ((1 - l) * x₀ + l * x₁) ((1 - l) * y₀ + l * y₁) ≤
      (1 - l) * invPerim x₀ y₀ + l * invPerim x₁ y₁ := by
  unfold invPerim perimeter
  set x := (1 - l) * x₀ + l * x₁
  set y := (1 - l) * y₀ + l * y₁
  have hmono : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
      speed (1 / x) (1 / y) t + speed (1 / y) (1 / x) t ≤
        (1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t) +
        l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t) := by
    intro t _
    have b1 := speed_inv_convex hx₀ hy₀ hx₁ hy₁ hl0 hl1 (t := t)
    have b2 := speed_inv_convex hy₀ hx₀ hy₁ hx₁ hl0 hl1 (t := t)
    linarith
  have hi1 : IntervalIntegrable (fun t => speed (1 / x) (1 / y) t + speed (1 / y) (1 / x) t)
      volume 0 (Real.pi / 2) :=
    ((speed_continuous _ _).add (speed_continuous _ _)).intervalIntegrable _ _
  have hiA : IntervalIntegrable (fun t =>
      (1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _))).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun t =>
      l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t)) volume 0 (Real.pi / 2) :=
    (continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t =>
      (1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t) +
      l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t))
      volume 0 (Real.pi / 2) := hiA.add hiB
  have hint := intervalIntegral.integral_mono_on Real.pi_div_two_pos.le hi1 hi2 hmono
  have hcomb : ∫ t in (0 : ℝ)..(Real.pi / 2),
      ((1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t) +
      l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t)) =
      (1 - l) * (∫ t in (0 : ℝ)..(Real.pi / 2),
        (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t)) +
      l * (∫ t in (0 : ℝ)..(Real.pi / 2),
        (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t)) := by
    rw [intervalIntegral.integral_add hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcomb] at hint
  linarith

lemma speed_inv_strict {x₀ y₀ x₁ y₁ l t : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hl0 : 0 < l) (hl1 : l < 1) (hne : (x₀, y₀) ≠ (x₁, y₁))
    (hcos : 0 < Real.cos t) (hsin : 0 < Real.sin t) :
    speed (1 / ((1 - l) * x₀ + l * x₁)) (1 / ((1 - l) * y₀ + l * y₁)) t <
      (1 - l) * speed (1 / x₀) (1 / y₀) t + l * speed (1 / x₁) (1 / y₁) t := by
  set x := (1 - l) * x₀ + l * x₁
  set y := (1 - l) * y₀ + l * y₁
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hinv_x_le : 1 / x ≤ (1 - l) / x₀ + l / x₁ := by
    have hdiff : (1 - l) / x₀ + l / x₁ - 1 / x = l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) := by
      field_simp [hx₀.ne', hx₁.ne', hx.ne']; dsimp [x]; ring
    have hnn : 0 ≤ l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) :=
      div_nonneg (mul_nonneg (mul_nonneg hl0.le (sub_nonneg.mpr hl1.le)) (sq_nonneg _)) (by positivity)
    linarith
  have hinv_y_le : 1 / y ≤ (1 - l) / y₀ + l / y₁ := by
    have hdiff : (1 - l) / y₀ + l / y₁ - 1 / y = l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) := by
      field_simp [hy₀.ne', hy₁.ne', hy.ne']; dsimp [y]; ring
    have hnn : 0 ≤ l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) :=
      div_nonneg (mul_nonneg (mul_nonneg hl0.le (sub_nonneg.mpr hl1.le)) (sq_nonneg _)) (by positivity)
    linarith
  have hs1 : speed (1 / x) (1 / y) t <
      speed ((1 - l) / x₀ + l / x₁) ((1 - l) / y₀ + l / y₁) t := by
    unfold speed
    apply Real.sqrt_lt_sqrt (by positivity)
    by_cases hxeq : x₀ = x₁
    · have hyeq : y₀ ≠ y₁ := fun h => hne (Prod.ext hxeq h)
      have hy_lt : 1 / y < (1 - l) / y₀ + l / y₁ := by
        have hdiff : (1 - l) / y₀ + l / y₁ - 1 / y = l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) := by
          field_simp [hy₀.ne', hy₁.ne', hy.ne']; dsimp [y]; ring
        have hpos : 0 < l * (1 - l) * (y₀ - y₁) ^ 2 / (y₀ * y₁ * y) :=
          div_pos (mul_pos (mul_pos hl0 (sub_pos.mpr hl1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hyeq)))
            (by positivity)
        linarith
      have h1 : (1 / x * Real.cos t) ^ 2 ≤ (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 := by
        gcongr
      have h2 : (1 / y * Real.sin t) ^ 2 < (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2 := by
        gcongr
      linarith
    · have hx_lt : 1 / x < (1 - l) / x₀ + l / x₁ := by
        have hdiff : (1 - l) / x₀ + l / x₁ - 1 / x = l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) := by
          field_simp [hx₀.ne', hx₁.ne', hx.ne']; dsimp [x]; ring
        have hpos : 0 < l * (1 - l) * (x₀ - x₁) ^ 2 / (x₀ * x₁ * x) :=
          div_pos (mul_pos (mul_pos hl0 (sub_pos.mpr hl1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxeq)))
            (by positivity)
        linarith
      have h1 : (1 / x * Real.cos t) ^ 2 < (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 := by
        gcongr
      have h2 : (1 / y * Real.sin t) ^ 2 ≤ (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2 := by
        gcongr
      linarith
  have hs2 : speed ((1 - l) / x₀ + l / x₁) ((1 - l) / y₀ + l / y₁) t ≤
      (1 - l) * speed (1 / x₀) (1 / y₀) t + l * speed (1 / x₁) (1 / y₁) t := by
    unfold speed
    have hlhs : (((1 - l) / x₀ + l / x₁) * Real.cos t) ^ 2 +
        (((1 - l) / y₀ + l / y₁) * Real.sin t) ^ 2 =
        ((1 - l) / x₀ * Real.cos t + l / x₁ * Real.cos t) ^ 2 +
        ((1 - l) / y₀ * Real.sin t + l / y₁ * Real.sin t) ^ 2 := by ring
    have hr0 : (1 - l) * Real.sqrt ((1 / x₀ * Real.cos t) ^ 2 + (1 / y₀ * Real.sin t) ^ 2) =
        Real.sqrt (((1 - l) / x₀ * Real.cos t) ^ 2 + ((1 - l) / y₀ * Real.sin t) ^ 2) := by
      have hpoly : ((1 - l) / x₀ * Real.cos t) ^ 2 + ((1 - l) / y₀ * Real.sin t) ^ 2 =
          (1 - l) ^ 2 * ((1 / x₀ * Real.cos t) ^ 2 + (1 / y₀ * Real.sin t) ^ 2) := by ring
      rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hl1.le)]
    have hr1 : l * Real.sqrt ((1 / x₁ * Real.cos t) ^ 2 + (1 / y₁ * Real.sin t) ^ 2) =
        Real.sqrt ((l / x₁ * Real.cos t) ^ 2 + (l / y₁ * Real.sin t) ^ 2) := by
      have hpoly : (l / x₁ * Real.cos t) ^ 2 + (l / y₁ * Real.sin t) ^ 2 =
          l ^ 2 * ((1 / x₁ * Real.cos t) ^ 2 + (1 / y₁ * Real.sin t) ^ 2) := by ring
      rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0.le]
    rw [hlhs, hr0, hr1, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    set u₀ := (1 - l) / x₀ * Real.cos t
    set v₀ := (1 - l) / y₀ * Real.sin t
    set u₁ := l / x₁ * Real.cos t
    set v₁ := l / y₁ * Real.sin t
    have hsq0 : Real.sqrt (u₀ ^ 2 + v₀ ^ 2) ^ 2 = u₀ ^ 2 + v₀ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq1 : Real.sqrt (u₁ ^ 2 + v₁ ^ 2) ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hcross_sq : (u₀ * u₁ + v₀ * v₁) ^ 2 ≤
        (Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sqrt (u₁ ^ 2 + v₁ ^ 2)) ^ 2 := by
      rw [mul_pow, hsq0, hsq1]
      nlinarith [sq_nonneg (u₀ * v₁ - v₀ * u₁)]
    have hcross : u₀ * u₁ + v₀ * v₁ ≤
        Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sqrt (u₁ ^ 2 + v₁ ^ 2) :=
      (abs_le_of_sq_le_sq' hcross_sq (by positivity)).2
    nlinarith [hsq0, hsq1, hcross]
  exact lt_of_lt_of_le hs1 hs2

lemma invPerim_strict_convex {x₀ y₀ x₁ y₁ l : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hx₁ : 0 < x₁) (hy₁ : 0 < y₁)
    (hl0 : 0 < l) (hl1 : l < 1) (hne : (x₀, y₀) ≠ (x₁, y₁)) :
    invPerim ((1 - l) * x₀ + l * x₁) ((1 - l) * y₀ + l * y₁) <
      (1 - l) * invPerim x₀ y₀ + l * invPerim x₁ y₁ := by
  unfold invPerim perimeter
  set x := (1 - l) * x₀ + l * x₁
  set y := (1 - l) * y₀ + l * y₁
  let diff : ℝ → ℝ := fun t =>
    ((1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t) +
      l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t)) -
    (speed (1 / x) (1 / y) t + speed (1 / y) (1 / x) t)
  have hdiff_cont : Continuous diff := by
    dsimp [diff]
    exact ((continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _))).add
      (continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _)))).sub
      ((speed_continuous _ _).add (speed_continuous _ _))
  have hdiff_nonneg : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ diff t := by
    intro t _
    have b1 := speed_inv_convex hx₀ hy₀ hx₁ hy₁ hl0.le hl1.le (t := t)
    have b2 := speed_inv_convex hy₀ hx₀ hy₁ hx₁ hl0.le hl1.le (t := t)
    dsimp [diff]
    linarith
  have hstrict_at : 0 < diff (Real.pi / 4) := by
    have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have s1 := speed_inv_strict hx₀ hy₀ hx₁ hy₁ hl0 hl1 hne hcos hsin
    have s2 := speed_inv_convex hy₀ hx₀ hy₁ hx₁ hl0.le hl1.le (t := Real.pi / 4)
    dsimp [diff]
    linarith
  have hpi4 : Real.pi / 4 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hint_pos : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), diff t :=
    intervalIntegral.integral_pos Real.pi_div_two_pos hdiff_cont.continuousOn
      (fun t ht => hdiff_nonneg t (Ioc_subset_Icc_self ht)) ⟨Real.pi / 4, hpi4, hstrict_at⟩
  have hint_eq : ∫ t in (0 : ℝ)..(Real.pi / 2), diff t =
      ((1 - l) * (∫ t in (0 : ℝ)..(Real.pi / 2), (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t)) +
      l * (∫ t in (0 : ℝ)..(Real.pi / 2), (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t))) -
      (∫ t in (0 : ℝ)..(Real.pi / 2), (speed (1 / x) (1 / y) t + speed (1 / y) (1 / x) t)) := by
    have hiA : IntervalIntegrable (fun t =>
        (1 - l) * (speed (1 / x₀) (1 / y₀) t + speed (1 / y₀) (1 / x₀) t)) volume 0 (Real.pi / 2) :=
      (continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _))).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun t =>
        l * (speed (1 / x₁) (1 / y₁) t + speed (1 / y₁) (1 / x₁) t)) volume 0 (Real.pi / 2) :=
      (continuous_const.mul ((speed_continuous _ _).add (speed_continuous _ _))).intervalIntegrable _ _
    have hiC : IntervalIntegrable (fun t => speed (1 / x) (1 / y) t + speed (1 / y) (1 / x) t)
        volume 0 (Real.pi / 2) :=
      ((speed_continuous _ _).add (speed_continuous _ _)).intervalIntegrable _ _
    dsimp [diff]
    rw [intervalIntegral.integral_sub (hiA.add hiB) hiC, intervalIntegral.integral_add hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

end Section1

section Section2

structure Sym2 where
  p : ℝ
  r : ℝ
  q : ℝ

lemma Sym2.ext {A B : Sym2} (hp : A.p = B.p) (hr : A.r = B.r) (hq : A.q = B.q) : A = B := by
  cases A; cases B; congr

def Sym2.isPosDef (M : Sym2) : Prop := 0 < M.p ∧ 0 < M.p * M.q - M.r ^ 2

def Sym2.apply (M : Sym2) (v : Point) : Point :=
  (M.p * v.1 + M.r * v.2, M.r * v.1 + M.q * v.2)

def Sym2.disc (M : Sym2) : ℝ := Real.sqrt ((M.p - M.q) ^ 2 + 4 * M.r ^ 2)

def Sym2.eig1 (M : Sym2) : ℝ := (M.p + M.q + M.disc) / 2

def Sym2.eig2 (M : Sym2) : ℝ := (M.p + M.q - M.disc) / 2

def Sym2.perim (M : Sym2) : ℝ := invPerim M.eig1 M.eig2

lemma Sym2.isPosDef.q_pos {M : Sym2} (hM : M.isPosDef) : 0 < M.q := by
  have h1 : 0 < M.p := hM.1
  have h2 : M.r ^ 2 < M.p * M.q := by linarith [hM.2]
  have h3 : 0 < M.p * M.q := lt_of_le_of_lt (sq_nonneg M.r) h2
  exact pos_of_mul_pos_right h3 h1.le

lemma Sym2.disc_sq (M : Sym2) : M.disc ^ 2 = (M.p - M.q) ^ 2 + 4 * M.r ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma Sym2.disc_nonneg (M : Sym2) : 0 ≤ M.disc := Real.sqrt_nonneg _

lemma Sym2.eig_add (M : Sym2) : M.eig1 + M.eig2 = M.p + M.q := by
  unfold Sym2.eig1 Sym2.eig2
  ring

lemma Sym2.eig_mul (M : Sym2) : M.eig1 * M.eig2 = M.p * M.q - M.r ^ 2 := by
  unfold Sym2.eig1 Sym2.eig2
  have h := M.disc_sq
  nlinarith

lemma Sym2.eig2_le_eig1 (M : Sym2) : M.eig2 ≤ M.eig1 := by
  unfold Sym2.eig1 Sym2.eig2
  linarith [M.disc_nonneg]

lemma Sym2.eig2_pos {M : Sym2} (hM : M.isPosDef) : 0 < M.eig2 := by
  have hsum : 0 < M.eig1 + M.eig2 := by rw [M.eig_add]; linarith [hM.1, hM.q_pos]
  have hmul : 0 < M.eig1 * M.eig2 := by rw [M.eig_mul]; exact hM.2
  by_contra hle
  push Not at hle
  have h1 : 0 < M.eig1 := by linarith
  have h2 : M.eig1 * M.eig2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hle
  linarith

lemma Sym2.eig1_pos {M : Sym2} (hM : M.isPosDef) : 0 < M.eig1 :=
  lt_of_lt_of_le (M.eig2_pos hM) M.eig2_le_eig1

lemma Sym2.isPosDef_convex {M₀ M₁ : Sym2} (h₀ : M₀.isPosDef) (h₁ : M₁.isPosDef)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (⟨(1 - l) * M₀.p + l * M₁.p, (1 - l) * M₀.r + l * M₁.r,
      (1 - l) * M₀.q + l * M₁.q⟩ : Sym2).isPosDef := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hl0 with rfl | hl0'
    · simpa using h₀.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl1) h₀.1.le) (mul_pos hl0' h₁.1)
  · have hp0 : 0 < M₀.p := h₀.1
    have hp1 : 0 < M₁.p := h₁.1
    have hd0 : 0 < M₀.p * M₀.q - M₀.r ^ 2 := h₀.2
    have hd1 : 0 < M₁.p * M₁.q - M₁.r ^ 2 := h₁.2
    have hcross_mul : 0 < M₀.p * M₁.p * (M₀.p * M₁.q + M₁.p * M₀.q - 2 * M₀.r * M₁.r) := by
      have hid : M₀.p * M₁.p * (M₀.p * M₁.q + M₁.p * M₀.q - 2 * M₀.r * M₁.r) =
          M₀.p ^ 2 * (M₁.p * M₁.q - M₁.r ^ 2) + M₁.p ^ 2 * (M₀.p * M₀.q - M₀.r ^ 2) +
          (M₀.p * M₁.r - M₁.p * M₀.r) ^ 2 := by ring
      rw [hid]
      positivity
    have hcross : 0 < M₀.p * M₁.q + M₁.p * M₀.q - 2 * M₀.r * M₁.r :=
      pos_of_mul_pos_right hcross_mul (by positivity)
    have hid_det : ((1 - l) * M₀.p + l * M₁.p) * ((1 - l) * M₀.q + l * M₁.q) -
        ((1 - l) * M₀.r + l * M₁.r) ^ 2 =
        (1 - l) ^ 2 * (M₀.p * M₀.q - M₀.r ^ 2) + l ^ 2 * (M₁.p * M₁.q - M₁.r ^ 2) +
        l * (1 - l) * (M₀.p * M₁.q + M₁.p * M₀.q - 2 * M₀.r * M₁.r) := by ring
    rw [hid_det]
    rcases eq_or_lt_of_le hl0 with rfl | hl0'
    · simpa using hd0
    · rcases eq_or_lt_of_le hl1 with rfl | hl1'
      · simpa using hd1
      · positivity

lemma Sym2.disc_convex {M₀ M₁ : Sym2} {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (⟨(1 - l) * M₀.p + l * M₁.p, (1 - l) * M₀.r + l * M₁.r,
      (1 - l) * M₀.q + l * M₁.q⟩ : Sym2).disc ≤ (1 - l) * M₀.disc + l * M₁.disc := by
  set M : Sym2 := ⟨(1 - l) * M₀.p + l * M₁.p, (1 - l) * M₀.r + l * M₁.r,
    (1 - l) * M₀.q + l * M₁.q⟩
  unfold Sym2.disc
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq0 : M₀.disc ^ 2 = (M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2 := M₀.disc_sq
  have hsq1 : M₁.disc ^ 2 = (M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2 := M₁.disc_sq
  have hcross_sq : ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) ^ 2 ≤
      (M₀.disc * M₁.disc) ^ 2 := by
    rw [mul_pow, hsq0, hsq1]
    nlinarith [sq_nonneg ((M₀.p - M₀.q) * (2 * M₁.r) - (2 * M₀.r) * (M₁.p - M₁.q))]
  have hcross : (M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r ≤ M₀.disc * M₁.disc :=
    (abs_le_of_sq_le_sq' hcross_sq (mul_nonneg M₀.disc_nonneg M₁.disc_nonneg)).2
  have hpoly : (M.p - M.q) ^ 2 + 4 * M.r ^ 2 =
      (1 - l) ^ 2 * ((M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2) +
      l ^ 2 * ((M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2) +
      2 * (1 - l) * l * ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) := by
    dsimp [M]; ring
  rw [hpoly, ← hsq0, ← hsq1]
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1
  have hsq_exp : ((1 - l) * M₀.disc + l * M₁.disc) ^ 2 =
      (1 - l) ^ 2 * M₀.disc ^ 2 + l ^ 2 * M₁.disc ^ 2 +
      2 * (1 - l) * l * (M₀.disc * M₁.disc) := by ring
  have hnorm_sq : ((1 - l) * Real.sqrt (M₀.disc ^ 2) + l * Real.sqrt (M₁.disc ^ 2)) ^ 2 =
      ((1 - l) * M₀.disc + l * M₁.disc) ^ 2 := by
    rw [Real.sqrt_sq M₀.disc_nonneg, Real.sqrt_sq M₁.disc_nonneg]
  rw [hnorm_sq, hsq_exp]
  have hmul : 2 * (1 - l) * l * ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) ≤
      2 * (1 - l) * l * (M₀.disc * M₁.disc) := by
    gcongr
  linarith

lemma Sym2.perim_strict_convex {M₀ M₁ : Sym2} (h₀ : M₀.isPosDef) (h₁ : M₁.isPosDef)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hne : M₀ ≠ M₁) :
    (⟨(1 - l) * M₀.p + l * M₁.p, (1 - l) * M₀.r + l * M₁.r,
      (1 - l) * M₀.q + l * M₁.q⟩ : Sym2).perim <
      (1 - l) * M₀.perim + l * M₁.perim := by
  set M : Sym2 := ⟨(1 - l) * M₀.p + l * M₁.p, (1 - l) * M₀.r + l * M₁.r,
    (1 - l) * M₀.q + l * M₁.q⟩
  set xbar := (1 - l) * M₀.eig1 + l * M₁.eig1
  set ybar := (1 - l) * M₀.eig2 + l * M₁.eig2
  have hx0 : 0 < M₀.eig1 := M₀.eig1_pos h₀
  have hy0 : 0 < M₀.eig2 := M₀.eig2_pos h₀
  have hx1 : 0 < M₁.eig1 := M₁.eig1_pos h₁
  have hy1 : 0 < M₁.eig2 := M₁.eig2_pos h₁
  have hxbar : 0 < xbar := by positivity
  have hybar : 0 < ybar := by positivity
  have hsum : M.eig1 + M.eig2 = xbar + ybar := by
    rw [M.eig_add]
    have h0' := M₀.eig_add
    have h1' := M₁.eig_add
    calc M.p + M.q
      _ = (1 - l) * (M₀.p + M₀.q) + l * (M₁.p + M₁.q) := by dsimp [M]; ring
      _ = (1 - l) * (M₀.eig1 + M₀.eig2) + l * (M₁.eig1 + M₁.eig2) := by rw [h0', h1']
      _ = xbar + ybar := by dsimp [xbar, ybar]; ring
  have hdiff_M : M.eig1 - M.eig2 = M.disc := by
    unfold Sym2.eig1 Sym2.eig2; ring
  have hdiff_bar : xbar - ybar = (1 - l) * M₀.disc + l * M₁.disc := by
    have d0 : M₀.eig1 - M₀.eig2 = M₀.disc := by unfold Sym2.eig1 Sym2.eig2; ring
    have d1 : M₁.eig1 - M₁.eig2 = M₁.disc := by unfold Sym2.eig1 Sym2.eig2; ring
    calc xbar - ybar = (1 - l) * (M₀.eig1 - M₀.eig2) + l * (M₁.eig1 - M₁.eig2) := by
          dsimp [xbar, ybar]; ring
      _ = (1 - l) * M₀.disc + l * M₁.disc := by rw [d0, d1]
  have hdisc : M.disc ≤ xbar - ybar := by
    rw [hdiff_bar]
    exact Sym2.disc_convex hl0.le hl1.le
  by_cases heig : (M₀.eig1, M₀.eig2) = (M₁.eig1, M₁.eig2)
  · have he1 : M₀.eig1 = M₁.eig1 := congr_arg Prod.fst heig
    have he2 : M₀.eig2 = M₁.eig2 := congr_arg Prod.snd heig
    have htr : M₀.p + M₀.q = M₁.p + M₁.q := by
      rw [← M₀.eig_add, ← M₁.eig_add, he1, he2]
    have hdisc_eq : M₀.disc = M₁.disc := by
      have d0 : M₀.eig1 - M₀.eig2 = M₀.disc := by unfold Sym2.eig1 Sym2.eig2; ring
      have d1 : M₁.eig1 - M₁.eig2 = M₁.disc := by unfold Sym2.eig1 Sym2.eig2; ring
      linarith
    have hvec_ne : (M₀.p - M₀.q, 2 * M₀.r) ≠ (M₁.p - M₁.q, 2 * M₁.r) := by
      intro heqv
      have h1' := congr_arg Prod.fst heqv
      have h2' := congr_arg Prod.snd heqv
      apply hne
      apply Sym2.ext <;> linarith
    have hbar_pos : 0 < xbar - ybar := by
      rw [hdiff_bar, ← hdisc_eq]
      by_contra hle
      have hd0 : M₀.disc = 0 := by linarith [M₀.disc_nonneg]
      have hsq0 : (M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2 = 0 := by
        rw [← M₀.disc_sq, hd0]; norm_num
      have hsq1 : (M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2 = 0 := by
        rw [← M₁.disc_sq, ← hdisc_eq, hd0]; norm_num
      have hpq0 : M₀.p - M₀.q = 0 := by
        have : (M₀.p - M₀.q) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (2 * M₀.r)]) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hr0 : M₀.r = 0 := by
        have : M₀.r ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (M₀.p - M₀.q)]) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hpq1 : M₁.p - M₁.q = 0 := by
        have : (M₁.p - M₁.q) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (2 * M₁.r)]) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hr1 : M₁.r = 0 := by
        have : M₁.r ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (M₁.p - M₁.q)]) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      exact hvec_ne (Prod.ext (by linarith) (by linarith))
    have hdisc_lt : M.disc < xbar - ybar := by
      by_contra hge
      have heq_disc : M.disc = (1 - l) * M₀.disc + l * M₁.disc := by
        rw [← hdiff_bar]; exact le_antisymm hdisc (le_of_not_gt hge)
      have hsq_eq : M.disc ^ 2 = ((1 - l) * M₀.disc + l * M₁.disc) ^ 2 := by rw [heq_disc]
      have hpoly : M.disc ^ 2 =
          (1 - l) ^ 2 * ((M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2) +
          l ^ 2 * ((M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2) +
          2 * (1 - l) * l * ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) := by
        rw [M.disc_sq]; dsimp [M]; ring
      rw [hpoly, ← M₀.disc_sq, ← M₁.disc_sq] at hsq_eq
      have hsq_rhs : ((1 - l) * M₀.disc + l * M₁.disc) ^ 2 =
          (1 - l) ^ 2 * M₀.disc ^ 2 + l ^ 2 * M₁.disc ^ 2 +
          2 * (1 - l) * l * (M₀.disc * M₁.disc) := by ring
      rw [hsq_rhs] at hsq_eq
      have hcross_eq : (M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r = M₀.disc * M₁.disc := by
        have hpos_l : 2 * (1 - l) * l ≠ 0 := by
          have : 0 < 1 - l := sub_pos.mpr hl1
          positivity
        exact mul_left_cancel₀ hpos_l (by linarith)
      have hcross_sq : ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) ^ 2 =
          (M₀.disc * M₁.disc) ^ 2 := by rw [hcross_eq]
      rw [mul_pow, M₀.disc_sq, M₁.disc_sq] at hcross_sq
      have hlag : ((M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2) * ((M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2) -
          ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) ^ 2 =
          ((M₀.p - M₀.q) * (2 * M₁.r) - (2 * M₀.r) * (M₁.p - M₁.q)) ^ 2 := by ring
      have hdet_sq : ((M₀.p - M₀.q) * (2 * M₁.r) - (2 * M₀.r) * (M₁.p - M₁.q)) ^ 2 = 0 := by
        rw [← hlag, hcross_sq, sub_self]
      have hdet0 : (M₀.p - M₀.q) * (2 * M₁.r) - (2 * M₀.r) * (M₁.p - M₁.q) = 0 :=
        sq_eq_zero_iff.mp hdet_sq
      have hnorm_eq : (M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2 = (M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2 := by
        rw [← M₀.disc_sq, ← M₁.disc_sq, hdisc_eq]
      have hprod_eq : (M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r =
          (M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2 := by
        have hs0 := M₀.disc_sq
        have hs1 := M₁.disc_sq
        have : M₀.disc * M₁.disc = M₀.disc ^ 2 := by rw [← hdisc_eq, sq]
        linarith
      have hdiff_id : ((M₀.p - M₀.q) - (M₁.p - M₁.q)) ^ 2 + (2 * M₀.r - 2 * M₁.r) ^ 2 =
          ((M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2) + ((M₁.p - M₁.q) ^ 2 + 4 * M₁.r ^ 2) -
          2 * ((M₀.p - M₀.q) * (M₁.p - M₁.q) + 4 * M₀.r * M₁.r) := by ring
      have hdiff_sq : ((M₀.p - M₀.q) - (M₁.p - M₁.q)) ^ 2 + (2 * M₀.r - 2 * M₁.r) ^ 2 = 0 := by
        linarith [hdiff_id, hnorm_eq, hprod_eq]
      have h1_zero : ((M₀.p - M₀.q) - (M₁.p - M₁.q)) ^ 2 = 0 := by
        linarith only [hdiff_sq, sq_nonneg ((M₀.p - M₀.q) - (M₁.p - M₁.q)), sq_nonneg (2 * M₀.r - 2 * M₁.r)]
      have ha : M₀.p - M₀.q = M₁.p - M₁.q := eq_of_sub_eq_zero (sq_eq_zero_iff.mp h1_zero)
      have h2_zero : (2 * M₀.r - 2 * M₁.r) ^ 2 = 0 := by linarith only [hdiff_sq, h1_zero]
      have hb : 2 * M₀.r = 2 * M₁.r := eq_of_sub_eq_zero (sq_eq_zero_iff.mp h2_zero)
      exact hvec_ne (Prod.ext ha hb)
    let a := (1 + M.disc / (xbar - ybar)) / 2
    have ha0 : 0 < a := by
      have : 0 ≤ M.disc / (xbar - ybar) := div_nonneg M.disc_nonneg hbar_pos.le
      dsimp [a]; linarith
    have ha1 : a < 1 := by
      have : M.disc / (xbar - ybar) < 1 := (div_lt_one hbar_pos).mpr hdisc_lt
      dsimp [a]; linarith
    have hMe1 : M.eig1 = (1 - a) * ybar + a * xbar := by
      have hid : (1 - a) * ybar + a * xbar = (xbar + ybar) / 2 + M.disc / 2 := by
        dsimp [a]; field_simp [hbar_pos.ne']; ring
      linarith [hsum, hdiff_M]
    have hMe2 : M.eig2 = (1 - a) * xbar + a * ybar := by
      have hid : (1 - a) * xbar + a * ybar = (xbar + ybar) / 2 - M.disc / 2 := by
        dsimp [a]; field_simp [hbar_pos.ne']; ring
      linarith [hsum, hdiff_M]
    have hstep1 : M.perim < (1 - a) * invPerim ybar xbar + a * invPerim xbar ybar := by
      unfold Sym2.perim
      rw [hMe1, hMe2]
      exact invPerim_strict_convex hybar hxbar hxbar hybar ha0 ha1
        (fun h => hbar_pos.ne' (sub_eq_zero.mpr (congr_arg Prod.fst h).symm))
    have hstep2 : (1 - a) * invPerim ybar xbar + a * invPerim xbar ybar = invPerim xbar ybar := by
      rw [invPerim_comm ybar xbar]; ring
    have hstep3 : invPerim xbar ybar = (1 - l) * M₀.perim + l * M₁.perim := by
      unfold Sym2.perim
      dsimp [xbar, ybar]
      rw [he1, he2]
      ring
    linarith
  · have hbar_conv : invPerim xbar ybar < (1 - l) * M₀.perim + l * M₁.perim :=
      invPerim_strict_convex hx0 hy0 hx1 hy1 hl0 hl1 heig
    by_cases hbar_eq : xbar = ybar
    · have hdisc0 : M.disc = 0 := by
        have : M.disc ≤ 0 := by linarith
        exact le_antisymm this M.disc_nonneg
      have hMe1 : M.eig1 = xbar := by linarith [hsum, hdiff_M, hdisc0, hbar_eq]
      have hMe2 : M.eig2 = ybar := by linarith [hsum, hdiff_M, hdisc0, hbar_eq]
      have hm : M.perim = invPerim xbar ybar := by unfold Sym2.perim; rw [hMe1, hMe2]
      linarith
    · have hbar_pos : 0 < xbar - ybar :=
        lt_of_le_of_ne (le_trans M.disc_nonneg hdisc) (sub_ne_zero.mpr hbar_eq).symm
      let a := (1 + M.disc / (xbar - ybar)) / 2
      have ha0 : 0 ≤ a := by
        have : 0 ≤ M.disc / (xbar - ybar) := div_nonneg M.disc_nonneg hbar_pos.le
        dsimp [a]; linarith
      have ha1 : a ≤ 1 := by
        have : M.disc / (xbar - ybar) ≤ 1 := (div_le_one hbar_pos).mpr hdisc
        dsimp [a]; linarith
      have hMe1 : M.eig1 = (1 - a) * ybar + a * xbar := by
        have hid : (1 - a) * ybar + a * xbar = (xbar + ybar) / 2 + M.disc / 2 := by
          dsimp [a]; field_simp [hbar_pos.ne']; ring
        linarith [hsum, hdiff_M]
      have hMe2 : M.eig2 = (1 - a) * xbar + a * ybar := by
        have hid : (1 - a) * xbar + a * ybar = (xbar + ybar) / 2 - M.disc / 2 := by
          dsimp [a]; field_simp [hbar_pos.ne']; ring
        linarith [hsum, hdiff_M]
      have hstep1 : M.perim ≤ (1 - a) * invPerim ybar xbar + a * invPerim xbar ybar := by
        unfold Sym2.perim; rw [hMe1, hMe2]
        exact invPerim_convex hybar hxbar hxbar hybar ha0 ha1
      have hstep2 : (1 - a) * invPerim ybar xbar + a * invPerim xbar ybar = invPerim xbar ybar := by
        rw [invPerim_comm ybar xbar]; ring
      linarith

def toSym2 (E : Ellipse) : Sym2 where
  p := (Real.cos E.angle) ^ 2 / E.a + (Real.sin E.angle) ^ 2 / E.b
  r := Real.cos E.angle * Real.sin E.angle * (1 / E.a - 1 / E.b)
  q := (Real.sin E.angle) ^ 2 / E.a + (Real.cos E.angle) ^ 2 / E.b

def toW (E : Ellipse) : Point := (toSym2 E).apply E.center

lemma toSym2_isPosDef (E : Ellipse) : (toSym2 E).isPosDef := by
  have ha : 0 < E.a := E.a_pos
  have hb : 0 < E.b := E.b_pos
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine ⟨?_, ?_⟩
  · unfold toSym2
    by_cases hc : Real.cos E.angle = 0
    · have hs : Real.sin E.angle ^ 2 = 1 := by nlinarith
      rw [hc, hs]; positivity
    · positivity
  · unfold toSym2
    have hdet : (Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b) *
        (Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b) -
        (Real.cos E.angle * Real.sin E.angle * (1 / E.a - 1 / E.b)) ^ 2 =
        (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) ^ 2 / (E.a * E.b) := by
      field_simp [ha.ne', hb.ne']; ring
    rw [hdet, hsc, one_pow]
    positivity

lemma toSym2_perim (E : Ellipse) : (toSym2 E).perim = perimeter E.a E.b := by
  have ha : 0 < E.a := E.a_pos
  have hb : 0 < E.b := E.b_pos
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hsum : (toSym2 E).p + (toSym2 E).q = 1 / E.a + 1 / E.b := by
    unfold toSym2
    calc (Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b) +
        (Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b)
      _ = (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) / E.a +
          (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) / E.b := by ring
      _ = 1 / E.a + 1 / E.b := by rw [hsc]
  have hdisc_sq : ((toSym2 E).p - (toSym2 E).q) ^ 2 + 4 * (toSym2 E).r ^ 2 = (1 / E.a - 1 / E.b) ^ 2 := by
    unfold toSym2
    have hpoly : (Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b -
        (Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b)) ^ 2 +
        4 * (Real.cos E.angle * Real.sin E.angle * (1 / E.a - 1 / E.b)) ^ 2 =
        (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) ^ 2 * (1 / E.a - 1 / E.b) ^ 2 := by
      field_simp [ha.ne', hb.ne']; ring
    rw [hpoly, hsc, one_pow, one_mul]
  have hdisc : (toSym2 E).disc = |1 / E.a - 1 / E.b| := by
    unfold Sym2.disc
    rw [hdisc_sq, Real.sqrt_sq_eq_abs]
  unfold Sym2.perim invPerim
  rcases le_total (1 / E.a) (1 / E.b) with hle | hle
  · have habs : |1 / E.a - 1 / E.b| = 1 / E.b - 1 / E.a := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have he1 : (toSym2 E).eig1 = 1 / E.b := by unfold Sym2.eig1; rw [hsum, hdisc, habs]; ring
    have he2 : (toSym2 E).eig2 = 1 / E.a := by unfold Sym2.eig2; rw [hsum, hdisc, habs]; ring
    rw [he1, he2, one_div_one_div, one_div_one_div, perimeter_comm]
  · have habs : |1 / E.a - 1 / E.b| = 1 / E.a - 1 / E.b := abs_of_nonneg (sub_nonneg.mpr hle)
    have he1 : (toSym2 E).eig1 = 1 / E.a := by unfold Sym2.eig1; rw [hsum, hdisc, habs]; ring
    have he2 : (toSym2 E).eig2 = 1 / E.b := by unfold Sym2.eig2; rw [hsum, hdisc, habs]; ring
    rw [he1, he2, one_div_one_div, one_div_one_div]

lemma toSym2_coord_sub (E : Ellipse) (x : Point) :
    ((toSym2 E).apply x - toW E) =
      (Real.cos E.angle * (coord E x).1 - Real.sin E.angle * (coord E x).2,
       Real.sin E.angle * (coord E x).1 + Real.cos E.angle * (coord E x).2) := by
  unfold toW toSym2 Sym2.apply coord
  have ha : E.a ≠ 0 := E.a_pos.ne'
  have hb : E.b ≠ 0 := E.b_pos.ne'
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  ext <;> dsimp <;> field_simp [ha, hb] <;>
    nlinarith [hsc, Real.cos E.angle, Real.sin E.angle]

lemma radiusSq_coord_eq (E : Ellipse) (x : Point) :
    radiusSq (coord E x) = radiusSq ((toSym2 E).apply x - toW E) := by
  rw [toSym2_coord_sub]
  unfold radiusSq
  dsimp only
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  calc (coord E x).1 ^ 2 + (coord E x).2 ^ 2
    _ = (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) *
        ((coord E x).1 ^ 2 + (coord E x).2 ^ 2) := by rw [hsc, one_mul]
    _ = (Real.cos E.angle * (coord E x).1 - Real.sin E.angle * (coord E x).2) ^ 2 +
        (Real.sin E.angle * (coord E x).1 + Real.cos E.angle * (coord E x).2) ^ 2 := by ring

def ofSym2 (M : Sym2) (hM : M.isPosDef) (w : Point) : Ellipse :=
  let det := M.p * M.q - M.r ^ 2
  let c₀ : Point := ((M.q * w.1 - M.r * w.2) / det, (-M.r * w.1 + M.p * w.2) / det)
  if _hd : M.disc = 0 then
    ⟨c₀, 0, 1 / M.eig1, 1 / M.eig2, one_div_pos.mpr (M.eig1_pos hM), one_div_pos.mpr (M.eig2_pos hM)⟩
  else
    let u := (M.p - M.q) / M.disc
    let θ := if 0 ≤ M.r then Real.arccos u / 2 else - Real.arccos u / 2
    ⟨c₀, θ, 1 / M.eig1, 1 / M.eig2, one_div_pos.mpr (M.eig1_pos hM), one_div_pos.mpr (M.eig2_pos hM)⟩

lemma ofSym2_toSym2_and_toW (M : Sym2) (hM : M.isPosDef) (w : Point) :
    toSym2 (ofSym2 M hM w) = M ∧ toW (ofSym2 M hM w) = w := by
  have he1 : 0 < M.eig1 := M.eig1_pos hM
  have he2 : 0 < M.eig2 := M.eig2_pos hM
  have hsym : toSym2 (ofSym2 M hM w) = M := by
    by_cases hd : M.disc = 0
    · have hsq : (M.p - M.q) ^ 2 + 4 * M.r ^ 2 = 0 := by rw [← M.disc_sq, hd]; norm_num
      have hpq_sq : (M.p - M.q) ^ 2 = 0 := by
        linarith only [hsq, sq_nonneg (M.p - M.q), sq_nonneg M.r]
      have hpq : M.p = M.q := eq_of_sub_eq_zero (sq_eq_zero_iff.mp hpq_sq)
      have hr_sq : M.r ^ 2 = 0 := by linarith only [hsq, hpq_sq]
      have hr : M.r = 0 := sq_eq_zero_iff.mp hr_sq
      have ha1 : M.eig1 = M.p := by unfold Sym2.eig1; rw [hd, hpq]; ring
      have ha2 : M.eig2 = M.q := by unfold Sym2.eig2; rw [hd, hpq]; ring
      unfold ofSym2 toSym2
      simp only [hd, ↓reduceDIte, Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, div_div_eq_mul_div, div_one, one_mul, ha1, ha2]
      apply Sym2.ext <;> simp [hpq, hr]
    · have hdpos : 0 < M.disc := lt_of_le_of_ne M.disc_nonneg (Ne.symm hd)
      set u := (M.p - M.q) / M.disc
      have hu_sq : u ^ 2 + (2 * M.r / M.disc) ^ 2 = 1 := by
        have hdsq := M.disc_sq
        dsimp [u]
        field_simp [hdpos.ne']
        linarith
      have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
        have h1 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * M.r / M.disc)]
        rw [mem_Icc]
        exact abs_le.mp ((sq_le_one_iff_abs_le_one u).mp h1)
      set α := Real.arccos u
      have hcos_α : Real.cos α = u := Real.cos_arccos hu_mem.1 hu_mem.2
      have hsin_α_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc
        ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
      have hsin_α_sq : Real.sin α ^ 2 = (2 * M.r / M.disc) ^ 2 := by
        have hsc := Real.cos_sq_add_sin_sq α
        rw [hcos_α] at hsc
        linarith
      have hsin_α : Real.sin α = |2 * M.r / M.disc| := by
        rw [← Real.sqrt_sq hsin_α_nn, hsin_α_sq, Real.sqrt_sq_eq_abs]
      set θ := if 0 ≤ M.r then α / 2 else - α / 2
      have hcos2 : Real.cos (2 * θ) = u := by
        by_cases hr : 0 ≤ M.r
        · simp only [θ, hr, ↓reduceIte, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hcos_α]
        · simp only [θ, hr, ↓reduceIte, show 2 * (-α / 2) = -α by ring, Real.cos_neg, hcos_α]
      have hsin2 : Real.sin (2 * θ) = 2 * M.r / M.disc := by
        by_cases hr : 0 ≤ M.r
        · simp only [θ, hr, ↓reduceIte, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), hsin_α]
          exact abs_of_nonneg (by positivity)
        · push Not at hr
          simp only [θ, hr.not_ge, ↓reduceIte, show 2 * (-α / 2) = -α by ring, Real.sin_neg, hsin_α]
          rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hdpos)]
          ring
      have hc2 : Real.cos θ ^ 2 = (1 + u) / 2 := by
        have := Real.cos_two_mul' θ
        have hsc := Real.cos_sq_add_sin_sq θ
        linarith
      have hs2 : Real.sin θ ^ 2 = (1 - u) / 2 := by
        have hsc := Real.cos_sq_add_sin_sq θ
        linarith
      have hcs : Real.cos θ * Real.sin θ = M.r / M.disc := by
        have h := Real.sin_two_mul θ
        rw [hsin2] at h
        calc Real.cos θ * Real.sin θ = (2 * Real.sin θ * Real.cos θ) / 2 := by ring
          _ = (2 * M.r / M.disc) / 2 := by rw [← h]
          _ = M.r / M.disc := by ring
      dsimp only [ofSym2, toSym2]
      simp only [hd, ↓reduceDIte, div_div_eq_mul_div, div_one, one_mul]
      have hediff : M.eig1 - M.eig2 = M.disc := by unfold Sym2.eig1 Sym2.eig2; ring
      have hesum : M.eig1 + M.eig2 = M.p + M.q := M.eig_add
      apply Sym2.ext
      · dsimp only
        change Real.cos θ ^ 2 * M.eig1 + Real.sin θ ^ 2 * M.eig2 = M.p
        rw [hc2, hs2]
        have : (1 + u) / 2 * M.eig1 + (1 - u) / 2 * M.eig2 =
            (M.eig1 + M.eig2) / 2 + u * (M.eig1 - M.eig2) / 2 := by ring
        rw [this, hesum, hediff]
        dsimp [u]
        field_simp [hdpos.ne']
        ring
      · dsimp only
        change Real.cos θ * Real.sin θ * (M.eig1 - M.eig2) = M.r
        rw [hcs, hediff]
        field_simp [hdpos.ne']
      · dsimp only
        change Real.sin θ ^ 2 * M.eig1 + Real.cos θ ^ 2 * M.eig2 = M.q
        rw [hc2, hs2]
        have : (1 - u) / 2 * M.eig1 + (1 + u) / 2 * M.eig2 =
            (M.eig1 + M.eig2) / 2 - u * (M.eig1 - M.eig2) / 2 := by ring
        rw [this, hesum, hediff]
        dsimp [u]
        field_simp [hdpos.ne']
        ring
  refine ⟨hsym, ?_⟩
  unfold toW
  rw [hsym]
  have hc₀ : (ofSym2 M hM w).center =
      ((M.q * w.1 - M.r * w.2) / (M.p * M.q - M.r ^ 2),
       (-M.r * w.1 + M.p * w.2) / (M.p * M.q - M.r ^ 2)) := by
    unfold ofSym2
    split_ifs <;> rfl
  rw [hc₀]
  unfold Sym2.apply
  have hdet : M.p * M.q - M.r ^ 2 ≠ 0 := hM.2.ne'
  ext <;> dsimp only
  · calc M.p * ((M.q * w.1 - M.r * w.2) / (M.p * M.q - M.r ^ 2)) +
        M.r * ((-M.r * w.1 + M.p * w.2) / (M.p * M.q - M.r ^ 2))
      _ = (M.p * M.q - M.r ^ 2) * w.1 / (M.p * M.q - M.r ^ 2) := by ring
      _ = w.1 := mul_div_cancel_left₀ _ hdet
  · calc M.r * ((M.q * w.1 - M.r * w.2) / (M.p * M.q - M.r ^ 2)) +
        M.q * ((-M.r * w.1 + M.p * w.2) / (M.p * M.q - M.r ^ 2))
      _ = (M.p * M.q - M.r ^ 2) * w.2 / (M.p * M.q - M.r ^ 2) := by ring
      _ = w.2 := mul_div_cancel_left₀ _ hdet

lemma hasDerivAt_sym2_perim_diag {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (H : Sym2) :
    HasDerivAt (fun t => (⟨1 / a + t * H.p, t * H.r, 1 / b + t * H.q⟩ : Sym2).perim)
      (-(a ^ 2 * axisSlope a b) * H.p - (b ^ 2 * axisSlope b a) * H.q) 0 := by
  let M : ℝ → Sym2 := fun t => ⟨1 / a + t * H.p, t * H.r, 1 / b + t * H.q⟩
  by_cases hab : a = b
  · subst hab
    set d := Real.sqrt ((H.p - H.q) ^ 2 + 4 * H.r ^ 2)
    let ν₁ : ℝ → ℝ := fun t => 1 / a + t * ((H.p + H.q + d) / 2)
    let ν₂ : ℝ → ℝ := fun t => 1 / a + t * ((H.p + H.q - d) / 2)
    have hdisc_t : ∀ t : ℝ, (M t).disc = |t| * d := by
      intro t
      unfold Sym2.disc
      dsimp [M]
      have hpoly : (1 / a + t * H.p - (1 / a + t * H.q)) ^ 2 + 4 * (t * H.r) ^ 2 =
          t ^ 2 * ((H.p - H.q) ^ 2 + 4 * H.r ^ 2) := by ring
      rw [hpoly, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    have hperim_eq : ∀ t : ℝ, (M t).perim = perimeter (1 / ν₁ t) (1 / ν₂ t) := by
      intro t
      unfold Sym2.perim invPerim
      rcases le_total 0 t with ht | ht
      · have he1 : (M t).eig1 = ν₁ t := by
          unfold Sym2.eig1; rw [hdisc_t t, abs_of_nonneg ht]; dsimp [M, ν₁]; ring
        have he2 : (M t).eig2 = ν₂ t := by
          unfold Sym2.eig2; rw [hdisc_t t, abs_of_nonneg ht]; dsimp [M, ν₂]; ring
        rw [he1, he2]
      · have he1 : (M t).eig1 = ν₂ t := by
          unfold Sym2.eig1; rw [hdisc_t t, abs_of_nonpos ht]; dsimp [M, ν₂]; ring
        have he2 : (M t).eig2 = ν₁ t := by
          unfold Sym2.eig2; rw [hdisc_t t, abs_of_nonpos ht]; dsimp [M, ν₁]; ring
        rw [he1, he2, perimeter_comm]
    have hν₁ : HasDerivAt ν₁ ((H.p + H.q + d) / 2) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((H.p + H.q + d) / 2)).const_add (1 / a)
      simpa [ν₁] using h
    have hν₂ : HasDerivAt ν₂ ((H.p + H.q - d) / 2) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((H.p + H.q - d) / 2)).const_add (1 / a)
      simpa [ν₂] using h
    have hν₁0 : ν₁ 0 = 1 / a := by simp [ν₁]
    have hν₂0 : ν₂ 0 = 1 / a := by simp [ν₂]
    have hα : HasDerivAt (fun t => 1 / ν₁ t) (-a ^ 2 * ((H.p + H.q + d) / 2)) 0 := by
      have hinv := hν₁.fun_inv (by rw [hν₁0]; positivity)
      have hring : -((H.p + H.q + d) / 2) / ν₁ 0 ^ 2 = -a ^ 2 * ((H.p + H.q + d) / 2) := by
        rw [hν₁0]; field_simp [ha.ne']
      rw [← hring]
      simpa only [one_div] using hinv
    have hβ : HasDerivAt (fun t => 1 / ν₂ t) (-a ^ 2 * ((H.p + H.q - d) / 2)) 0 := by
      have hinv := hν₂.fun_inv (by rw [hν₂0]; positivity)
      have hring : -((H.p + H.q - d) / 2) / ν₂ 0 ^ 2 = -a ^ 2 * ((H.p + H.q - d) / 2) := by
        rw [hν₂0]; field_simp [ha.ne']
      rw [← hring]
      simpa only [one_div] using hinv
    have hcomp := hasDerivAt_perimeter_comp ha ha (by simp [ν₁]) (by simp [ν₂]) hα hβ
    have hval : axisSlope a a * (-a ^ 2 * ((H.p + H.q + d) / 2)) +
        axisSlope a a * (-a ^ 2 * ((H.p + H.q - d) / 2)) =
        -(a ^ 2 * axisSlope a a) * H.p - (a ^ 2 * axisSlope a a) * H.q := by ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hperim_eq)
  · have hdiff_ne : 1 / a - 1 / b ≠ 0 := fun h => hab (by
      field_simp [ha.ne', hb.ne'] at h; linarith)
    have hd0_pos : 0 < (1 / a - 1 / b) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    have hquad_deriv : HasDerivAt (fun t => ((M t).p - (M t).q) ^ 2 + 4 * (M t).r ^ 2)
        (2 * (1 / a - 1 / b) * (H.p - H.q)) 0 := by
      have hfn : (fun t => ((M t).p - (M t).q) ^ 2 + 4 * (M t).r ^ 2) =
          (fun t => (1 / a - 1 / b + t * (H.p - H.q)) ^ 2 + 4 * (t * H.r) ^ 2) := by
        ext t; dsimp [M]; ring
      rw [hfn]
      have h1 : HasDerivAt (fun t => 1 / a - 1 / b + t * (H.p - H.q)) (H.p - H.q) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H.p - H.q)).const_add (1 / a - 1 / b)
      have h1_sq := h1.pow 2
      have h2 : HasDerivAt (fun t => t * H.r) H.r 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const H.r
      have h2_sq := (h2.pow 2).const_mul 4
      have hsum := h1_sq.fun_add h2_sq
      simpa using hsum
    have hdisc_deriv : HasDerivAt (fun t => (M t).disc)
        ((1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) 0 := by
      have hne0 : ((M 0).p - (M 0).q) ^ 2 + 4 * (M 0).r ^ 2 ≠ 0 := by
        simpa [M] using hd0_pos.ne'
      have hsq := hquad_deriv.sqrt hne0
      have hs0 : Real.sqrt (((M 0).p - (M 0).q) ^ 2 + 4 * (M 0).r ^ 2) = |1 / a - 1 / b| := by
        simp [M, Real.sqrt_sq_eq_abs]
      have hval : 2 * (1 / a - 1 / b) * (H.p - H.q) /
          (2 * Real.sqrt (((M 0).p - (M 0).q) ^ 2 + 4 * (M 0).r ^ 2)) =
          (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b| := by
        rw [hs0]
        field_simp [abs_ne_zero.mpr hdiff_ne]
      rw [hval] at hsq
      exact hsq
    have hpq_deriv : HasDerivAt (fun t => (M t).p + (M t).q) (H.p + H.q) 0 := by
      have hfn : (fun t => (M t).p + (M t).q) = (fun t => 1 / a + 1 / b + t * (H.p + H.q)) := by
        ext t; dsimp [M]; ring
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H.p + H.q)).const_add (1 / a + 1 / b)
    have he1_deriv : HasDerivAt (fun t => (M t).eig1)
        ((H.p + H.q + (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2) 0 :=
      (hpq_deriv.fun_add hdisc_deriv).div_const 2
    have he2_deriv : HasDerivAt (fun t => (M t).eig2)
        ((H.p + H.q - (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2) 0 :=
      (hpq_deriv.fun_sub hdisc_deriv).div_const 2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1ab : 1 / a > 1 / b := one_div_lt_one_div_of_lt ha hlt
      have habs : |1 / a - 1 / b| = 1 / a - 1 / b := abs_of_pos (sub_pos.mpr h1ab)
      have hdisc0 : (M 0).disc = 1 / a - 1 / b := by
        unfold Sym2.disc
        have : ((M 0).p - (M 0).q) ^ 2 + 4 * (M 0).r ^ 2 = (1 / a - 1 / b) ^ 2 := by
          dsimp [M]; ring
        rw [this, Real.sqrt_sq (sub_pos.mpr h1ab).le]
      have he1_0 : (M 0).eig1 = 1 / a := by
        unfold Sym2.eig1; rw [hdisc0]; dsimp [M]; ring
      have he2_0 : (M 0).eig2 = 1 / b := by
        unfold Sym2.eig2; rw [hdisc0]; dsimp [M]; ring
      have he1_d' : (H.p + H.q + (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2 = H.p := by
        rw [habs]; field_simp [(sub_pos.mpr h1ab).ne']; ring
      have he2_d' : (H.p + H.q - (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2 = H.q := by
        rw [habs]; field_simp [(sub_pos.mpr h1ab).ne']; ring
      rw [he1_d'] at he1_deriv
      rw [he2_d'] at he2_deriv
      have hα : HasDerivAt (fun t => 1 / (M t).eig1) (-a ^ 2 * H.p) 0 := by
        have hinv := he1_deriv.fun_inv (by rw [he1_0]; positivity)
        have hring : -H.p / (M 0).eig1 ^ 2 = -a ^ 2 * H.p := by
          rw [he1_0]; field_simp [ha.ne']
        rw [← hring]; simpa only [one_div] using hinv
      have hβ : HasDerivAt (fun t => 1 / (M t).eig2) (-b ^ 2 * H.q) 0 := by
        have hinv := he2_deriv.fun_inv (by rw [he2_0]; positivity)
        have hring : -H.q / (M 0).eig2 ^ 2 = -b ^ 2 * H.q := by
          rw [he2_0]; field_simp [hb.ne']
        rw [← hring]; simpa only [one_div] using hinv
      have hcomp := hasDerivAt_perimeter_comp ha hb (by simp [he1_0]) (by simp [he2_0]) hα hβ
      have hval : axisSlope a b * (-a ^ 2 * H.p) + axisSlope b a * (-b ^ 2 * H.q) =
          -(a ^ 2 * axisSlope a b) * H.p - (b ^ 2 * axisSlope b a) * H.q := by ring
      rw [hval] at hcomp
      exact hcomp
    · have h1ab : 1 / a < 1 / b := one_div_lt_one_div_of_lt hb hgt
      have habs : |1 / a - 1 / b| = 1 / b - 1 / a := by
        rw [abs_of_neg (sub_neg.mpr h1ab)]; ring
      have hdisc0 : (M 0).disc = 1 / b - 1 / a := by
        unfold Sym2.disc
        have : ((M 0).p - (M 0).q) ^ 2 + 4 * (M 0).r ^ 2 = (1 / b - 1 / a) ^ 2 := by
          dsimp [M]; ring
        rw [this, Real.sqrt_sq (sub_pos.mpr h1ab).le]
      have he1_0 : (M 0).eig1 = 1 / b := by
        unfold Sym2.eig1; rw [hdisc0]; dsimp [M]; ring
      have he2_0 : (M 0).eig2 = 1 / a := by
        unfold Sym2.eig2; rw [hdisc0]; dsimp [M]; ring
      have he1_d' : (H.p + H.q + (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2 = H.q := by
        rw [habs]; field_simp [(sub_pos.mpr h1ab).ne']; ring
      have he2_d' : (H.p + H.q - (1 / a - 1 / b) * (H.p - H.q) / |1 / a - 1 / b|) / 2 = H.p := by
        rw [habs]; field_simp [(sub_pos.mpr h1ab).ne']; ring
      rw [he1_d'] at he1_deriv
      rw [he2_d'] at he2_deriv
      have hα : HasDerivAt (fun t => 1 / (M t).eig1) (-b ^ 2 * H.q) 0 := by
        have hinv := he1_deriv.fun_inv (by rw [he1_0]; positivity)
        have hring : -H.q / (M 0).eig1 ^ 2 = -b ^ 2 * H.q := by
          rw [he1_0]; field_simp [hb.ne']
        rw [← hring]; simpa only [one_div] using hinv
      have hβ : HasDerivAt (fun t => 1 / (M t).eig2) (-a ^ 2 * H.p) 0 := by
        have hinv := he2_deriv.fun_inv (by rw [he2_0]; positivity)
        have hring : -H.p / (M 0).eig2 ^ 2 = -a ^ 2 * H.p := by
          rw [he2_0]; field_simp [ha.ne']
        rw [← hring]; simpa only [one_div] using hinv
      have hcomp := hasDerivAt_perimeter_comp hb ha (by simp [he1_0]) (by simp [he2_0]) hα hβ
      have hval : axisSlope b a * (-b ^ 2 * H.q) + axisSlope a b * (-a ^ 2 * H.p) =
          -(a ^ 2 * axisSlope a b) * H.p - (b ^ 2 * axisSlope b a) * H.q := by ring
      rw [hval] at hcomp
      exact hcomp

end Section2

section Section3

lemma radiusSq_add_le {x y : Point} (hx : radiusSq x ≤ 1) (hy : radiusSq y ≤ 1) :
    radiusSq (x + y) ≤ 4 := by
  unfold radiusSq at hx hy ⊢
  dsimp only [Prod.fst_add, Prod.snd_add]
  have h1 : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  have h2 : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ 1 := by nlinarith
  have h3 : x.1 * y.1 + x.2 * y.2 ≤ 1 := by nlinarith
  linarith

lemma encloses_param_bounds {v : Triangle} {E : Ellipse} (henc : Encloses v E)
    {P₀ : ℝ} (hP : perimeter E.a E.b ≤ P₀) :
    let M := toSym2 E
    let w := toW E
    let Δ := |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)|
    (0 < Δ) →
    4 / P₀ ≤ M.p ∧ M.p ≤ P₀ / Δ ∧
    -(P₀ / Δ) ≤ M.r ∧ M.r ≤ P₀ / Δ ∧
    4 / P₀ ≤ M.q ∧ M.q ≤ P₀ / Δ ∧
    (4 / P₀) ^ 2 ≤ M.p * M.q - M.r ^ 2 ∧
    |w.1| ≤ 1 + (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) ∧
    |w.2| ≤ 1 + (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by
  intro M w Δ hΔ
  have ha : 0 < E.a := E.a_pos
  have hb : 0 < E.b := E.b_pos
  have hPa : 4 * E.a ≤ perimeter E.a E.b := perimeter_ge_four_mul ha hb
  have hPb : 4 * E.b ≤ perimeter E.a E.b := by
    rw [perimeter_comm]; exact perimeter_ge_four_mul hb ha
  have hP0_pos : 0 < P₀ := lt_of_lt_of_le (by positivity) (hPa.trans hP)
  have h4a : 4 / P₀ ≤ 1 / E.a := by
    rw [div_le_div_iff₀ hP0_pos ha]
    nlinarith only [hPa, hP]
  have h4b : 4 / P₀ ≤ 1 / E.b := by
    rw [div_le_div_iff₀ hP0_pos hb]
    nlinarith only [hPb, hP]
  have hM_pos : M.isPosDef := toSym2_isPosDef E
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hMp_low : 4 / P₀ ≤ M.p := by
    dsimp [M, toSym2]
    have hc : 0 ≤ Real.cos E.angle ^ 2 := sq_nonneg _
    have hs : 0 ≤ Real.sin E.angle ^ 2 := sq_nonneg _
    calc 4 / P₀ = (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) * (4 / P₀) := by rw [hsc, one_mul]
      _ = Real.cos E.angle ^ 2 * (4 / P₀) + Real.sin E.angle ^ 2 * (4 / P₀) := by ring
      _ ≤ Real.cos E.angle ^ 2 * (1 / E.a) + Real.sin E.angle ^ 2 * (1 / E.b) := by gcongr
      _ = Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b := by ring
  have hMq_low : 4 / P₀ ≤ M.q := by
    dsimp [M, toSym2]
    have hc : 0 ≤ Real.cos E.angle ^ 2 := sq_nonneg _
    have hs : 0 ≤ Real.sin E.angle ^ 2 := sq_nonneg _
    calc 4 / P₀ = (Real.sin E.angle ^ 2 + Real.cos E.angle ^ 2) * (4 / P₀) := by
          rw [add_comm, hsc, one_mul]
      _ = Real.sin E.angle ^ 2 * (4 / P₀) + Real.cos E.angle ^ 2 * (4 / P₀) := by ring
      _ ≤ Real.sin E.angle ^ 2 * (1 / E.a) + Real.cos E.angle ^ 2 * (1 / E.b) := by gcongr
      _ = Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b := by ring
  have hdet_eq : M.p * M.q - M.r ^ 2 = 1 / (E.a * E.b) := by
    dsimp [M, toSym2]
    have hpoly : (Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b) *
        (Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b) -
        (Real.cos E.angle * Real.sin E.angle * (1 / E.a - 1 / E.b)) ^ 2 =
        (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) ^ 2 / (E.a * E.b) := by
      field_simp [ha.ne', hb.ne']; ring
    rw [hpoly, hsc, one_pow]
  have hdet_low : (4 / P₀) ^ 2 ≤ M.p * M.q - M.r ^ 2 := by
    rw [hdet_eq, show 1 / (E.a * E.b) = (1 / E.a) * (1 / E.b) by ring, sq]
    gcongr
  have h0 : radiusSq (M.apply (v 0) - w) ≤ 1 := by
    rw [← radiusSq_coord_eq E (v 0)]; exact henc 0
  have h1 : radiusSq (M.apply (v 1) - w) ≤ 1 := by
    rw [← radiusSq_coord_eq E (v 1)]; exact henc 1
  have h2 : radiusSq (M.apply (v 2) - w) ≤ 1 := by
    rw [← radiusSq_coord_eq E (v 2)]; exact henc 2
  let e₁ : Point := M.apply (v 1 - v 0)
  let e₂ : Point := M.apply (v 2 - v 0)
  have he1_eq : e₁ = (M.apply (v 1) - w) + -(M.apply (v 0) - w) := by
    ext <;> dsimp [e₁, Sym2.apply] <;> ring
  have he2_eq : e₂ = (M.apply (v 2) - w) + -(M.apply (v 0) - w) := by
    ext <;> dsimp [e₂, Sym2.apply] <;> ring
  have hneg0 : radiusSq (-(M.apply (v 0) - w)) ≤ 1 := by
    unfold radiusSq at h0 ⊢
    dsimp only [Prod.fst_neg, Prod.snd_neg]
    have heq : (-(M.apply (v 0) - w).1) ^ 2 + (-(M.apply (v 0) - w).2) ^ 2 =
        ((M.apply (v 0) - w).1) ^ 2 + ((M.apply (v 0) - w).2) ^ 2 := by ring
    linarith only [h0, heq]
  have he1_bnd : radiusSq e₁ ≤ 4 := he1_eq ▸ radiusSq_add_le h1 hneg0
  have he2_bnd : radiusSq e₂ ≤ 4 := he2_eq ▸ radiusSq_add_le h2 hneg0
  have hdet_apply : e₁.1 * e₂.2 - e₁.2 * e₂.1 =
      (M.p * M.q - M.r ^ 2) * (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
        ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) := by
    dsimp [e₁, e₂, Sym2.apply]
    ring
  have hdet_sq : (e₁.1 * e₂.2 - e₁.2 * e₂.1) ^ 2 ≤ 16 := by
    have hcs : (e₁.1 * e₂.2 - e₁.2 * e₂.1) ^ 2 ≤ radiusSq e₁ * radiusSq e₂ := by
      unfold radiusSq
      nlinarith only [sq_nonneg (e₁.1 * e₂.1 + e₁.2 * e₂.2)]
    have h44 : radiusSq e₁ * radiusSq e₂ ≤ 16 := by
      have hre1 : 0 ≤ radiusSq e₁ := by unfold radiusSq; positivity
      have hre2 : 0 ≤ radiusSq e₂ := by unfold radiusSq; positivity
      nlinarith only [he1_bnd, he2_bnd, hre1, hre2]
    linarith only [hcs, h44]
  have hdet_abs : |e₁.1 * e₂.2 - e₁.2 * e₂.1| ≤ 4 :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith only [hdet_sq]) (by norm_num))
  have hdet_upper : M.p * M.q - M.r ^ 2 ≤ 4 / Δ := by
    have h1' : |e₁.1 * e₂.2 - e₁.2 * e₂.1| = (M.p * M.q - M.r ^ 2) * Δ := by
      rw [hdet_apply, abs_mul, abs_of_pos hM_pos.2]
    rw [h1'] at hdet_abs
    exact (le_div_iff₀ hΔ).mpr hdet_abs
  have heig2_low : 4 / P₀ ≤ M.eig2 := by
    have hMeig2 : M.eig2 = min (1 / E.a) (1 / E.b) := by
      have h1 : M.eig1 + M.eig2 = 1 / E.a + 1 / E.b := by
        rw [M.eig_add]; dsimp [M, toSym2]
        calc (Real.cos E.angle ^ 2 / E.a + Real.sin E.angle ^ 2 / E.b) +
            (Real.sin E.angle ^ 2 / E.a + Real.cos E.angle ^ 2 / E.b)
          _ = (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) / E.a +
              (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) / E.b := by ring
          _ = 1 / E.a + 1 / E.b := by rw [hsc]
      have h2 : M.eig1 * M.eig2 = (1 / E.a) * (1 / E.b) := by
        rw [M.eig_mul, hdet_eq]; ring
      have hle := M.eig2_le_eig1
      have hsq : (M.eig1 - M.eig2) ^ 2 = (1 / E.a - 1 / E.b) ^ 2 := by
        have hid : (M.eig1 - M.eig2) ^ 2 = (M.eig1 + M.eig2) ^ 2 - 4 * (M.eig1 * M.eig2) := by ring
        have hid2 : (1 / E.a - 1 / E.b) ^ 2 = (1 / E.a + 1 / E.b) ^ 2 - 4 * ((1 / E.a) * (1 / E.b)) := by ring
        rw [hid, h1, h2, ← hid2]
      have hdiff : M.eig1 - M.eig2 = |1 / E.a - 1 / E.b| := by
        rw [← Real.sqrt_sq (sub_nonneg.mpr hle), hsq, Real.sqrt_sq_eq_abs]
      rcases le_total (1 / E.a) (1 / E.b) with h | h
      · have habs : |1 / E.a - 1 / E.b| = 1 / E.b - 1 / E.a := by
          rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
        rw [min_eq_left h]
        linarith only [h1, hdiff, habs]
      · have habs : |1 / E.a - 1 / E.b| = 1 / E.a - 1 / E.b := abs_of_nonneg (sub_nonneg.mpr h)
        rw [min_eq_right h]
        linarith only [h1, hdiff, habs]
    rw [hMeig2]
    exact le_min h4a h4b
  have heig1_up : M.eig1 ≤ P₀ / Δ := by
    have he2_pos : 0 < M.eig2 := M.eig2_pos hM_pos
    have hmul : M.eig1 * M.eig2 ≤ 4 / Δ := by rw [M.eig_mul]; exact hdet_upper
    calc M.eig1 = (M.eig1 * M.eig2) / M.eig2 := by field_simp [he2_pos.ne']
      _ ≤ (4 / Δ) / (4 / P₀) := by gcongr
      _ = P₀ / Δ := by field_simp [hΔ.ne', hP0_pos.ne']
  have hMp_up : M.p ≤ P₀ / Δ := by
    have : M.p ≤ M.eig1 := by
      unfold Sym2.eig1 Sym2.disc
      have hsq : |M.p - M.q| ≤ Real.sqrt ((M.p - M.q) ^ 2 + 4 * M.r ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg M.r])
      linarith only [hsq, le_abs_self (M.p - M.q), neg_le_abs (M.p - M.q)]
    exact this.trans heig1_up
  have hMq_up : M.q ≤ P₀ / Δ := by
    have : M.q ≤ M.eig1 := by
      unfold Sym2.eig1 Sym2.disc
      have hsq : |M.p - M.q| ≤ Real.sqrt ((M.p - M.q) ^ 2 + 4 * M.r ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg M.r])
      linarith only [hsq, le_abs_self (M.p - M.q), neg_le_abs (M.p - M.q)]
    exact this.trans heig1_up
  have hMr_abs : |M.r| ≤ P₀ / Δ := by
    have h1 : 2 * |M.r| ≤ M.disc := by
      unfold Sym2.disc
      have : (2 * |M.r|) ^ 2 ≤ (M.p - M.q) ^ 2 + 4 * M.r ^ 2 := by
        rw [mul_pow, sq_abs]; linarith only [sq_nonneg (M.p - M.q)]
      exact Real.le_sqrt_of_sq_le this
    have h2 : M.disc ≤ M.eig1 := by
      have hid : M.eig1 - M.eig2 = M.disc := by unfold Sym2.eig1 Sym2.eig2; ring
      linarith only [hid, M.eig2_pos hM_pos]
    have h3 : |M.r| ≤ M.eig1 := by linarith only [h1, h2, abs_nonneg M.r]
    exact h3.trans heig1_up
  have hMr_low : -(P₀ / Δ) ≤ M.r := (abs_le.mp hMr_abs).1
  have hMr_up : M.r ≤ P₀ / Δ := (abs_le.mp hMr_abs).2
  have hw0_1 : |w.1 - (M.apply (v 0)).1| ≤ 1 := by
    have hsq : (w.1 - (M.apply (v 0)).1) ^ 2 ≤ 1 ^ 2 := by
      unfold radiusSq at h0
      dsimp only [Prod.fst_sub, Prod.snd_sub] at h0
      have h2 : 0 ≤ ((M.apply (v 0)).2 - w.2) ^ 2 := sq_nonneg _
      have heq : (w.1 - (M.apply (v 0)).1) ^ 2 = ((M.apply (v 0)).1 - w.1) ^ 2 := by ring
      linarith only [h0, h2, heq]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using hsq) (by norm_num))
  have hw0_2 : |w.2 - (M.apply (v 0)).2| ≤ 1 := by
    have hsq : (w.2 - (M.apply (v 0)).2) ^ 2 ≤ 1 ^ 2 := by
      unfold radiusSq at h0
      dsimp only [Prod.fst_sub, Prod.snd_sub] at h0
      have h1 : 0 ≤ ((M.apply (v 0)).1 - w.1) ^ 2 := sq_nonneg _
      have heq : (w.2 - (M.apply (v 0)).2) ^ 2 = ((M.apply (v 0)).2 - w.2) ^ 2 := by ring
      linarith only [h0, h1, heq]
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using hsq) (by norm_num))
  have hM0_1 : |(M.apply (v 0)).1| ≤ (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by
    dsimp [Sym2.apply]
    have h4pos : 0 < 4 / P₀ := by positivity
    have hPD_pos : 0 < P₀ / Δ := div_pos hP0_pos hΔ
    have hp_abs : |M.p| ≤ P₀ / Δ := abs_le.mpr ⟨by linarith only [h4pos, hMp_low, hPD_pos], hMp_up⟩
    calc |M.p * (v 0).1 + M.r * (v 0).2|
      _ ≤ |M.p * (v 0).1| + |M.r * (v 0).2| := abs_add_le _ _
      _ = |M.p| * |(v 0).1| + |M.r| * |(v 0).2| := by rw [abs_mul, abs_mul]
      _ ≤ (P₀ / Δ) * |(v 0).1| + (P₀ / Δ) * |(v 0).2| := by gcongr
      _ = (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by ring
  have hM0_2 : |(M.apply (v 0)).2| ≤ (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by
    dsimp [Sym2.apply]
    have h4pos : 0 < 4 / P₀ := by positivity
    have hPD_pos : 0 < P₀ / Δ := div_pos hP0_pos hΔ
    have hq_abs : |M.q| ≤ P₀ / Δ := abs_le.mpr ⟨by linarith only [h4pos, hMq_low, hPD_pos], hMq_up⟩
    calc |M.r * (v 0).1 + M.q * (v 0).2|
      _ ≤ |M.r * (v 0).1| + |M.q * (v 0).2| := abs_add_le _ _
      _ = |M.r| * |(v 0).1| + |M.q| * |(v 0).2| := by rw [abs_mul, abs_mul]
      _ ≤ (P₀ / Δ) * |(v 0).1| + (P₀ / Δ) * |(v 0).2| := by gcongr
      _ = (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by ring
  have hw1 : |w.1| ≤ 1 + (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by
    have := abs_add_le (w.1 - (M.apply (v 0)).1) (M.apply (v 0)).1
    have htri : |w.1| ≤ |w.1 - (M.apply (v 0)).1| + |(M.apply (v 0)).1| := by simpa using this
    linarith only [htri, hw0_1, hM0_1]
  have hw2 : |w.2| ≤ 1 + (P₀ / Δ) * (|(v 0).1| + |(v 0).2|) := by
    have := abs_add_le (w.2 - (M.apply (v 0)).2) (M.apply (v 0)).2
    have htri : |w.2| ≤ |w.2 - (M.apply (v 0)).2| + |(M.apply (v 0)).2| := by simpa using this
    linarith only [htri, hw0_2, hM0_2]
  exact ⟨hMp_low, hMp_up, hMr_low, hMr_up, hMq_low, hMq_up, hdet_low, hw1, hw2⟩

lemma exists_least {v : Triangle} (hv : Noncollinear v) : ∃ E : Ellipse, Least v E := by
  let R : ℝ := 1 + radiusSq (v 1 - v 0) + radiusSq (v 2 - v 0)
  have hR1 : 1 ≤ R := by
    dsimp [R]
    linarith [show 0 ≤ radiusSq (v 1 - v 0) by unfold radiusSq; positivity,
              show 0 ≤ radiusSq (v 2 - v 0) by unfold radiusSq; positivity]
  have hRpos : 0 < R := by linarith
  let E₀ : Ellipse := ⟨v 0, 0, R, R, hRpos, hRpos⟩
  have hE₀_enc : Encloses v E₀ := by
    intro i
    dsimp [region, radiusSq, coord, E₀]
    rw [Real.cos_zero, Real.sin_zero]
    fin_cases i
    · simp
    · have hle : radiusSq (v 1 - v 0) ≤ R ^ 2 := by
        have : radiusSq (v 1 - v 0) ≤ R := by
          dsimp [R]; linarith [show 0 ≤ radiusSq (v 2 - v 0) by unfold radiusSq; positivity]
        nlinarith
      dsimp [radiusSq] at hle ⊢
      have heq : ((1 * ((v 1).1 - (v 0).1) + 0 * ((v 1).2 - (v 0).2)) / R) ^ 2 +
          ((-0 * ((v 1).1 - (v 0).1) + 1 * ((v 1).2 - (v 0).2)) / R) ^ 2 =
          (((v 1).1 - (v 0).1) ^ 2 + ((v 1).2 - (v 0).2) ^ 2) / R ^ 2 := by ring
      change ((1 * ((v 1).1 - (v 0).1) + 0 * ((v 1).2 - (v 0).2)) / R) ^ 2 +
          ((-0 * ((v 1).1 - (v 0).1) + 1 * ((v 1).2 - (v 0).2)) / R) ^ 2 ≤ 1
      rw [heq]
      exact (div_le_one (by positivity)).mpr hle
    · have hle : radiusSq (v 2 - v 0) ≤ R ^ 2 := by
        have : radiusSq (v 2 - v 0) ≤ R := by
          dsimp [R]; linarith [show 0 ≤ radiusSq (v 1 - v 0) by unfold radiusSq; positivity]
        nlinarith
      dsimp [radiusSq] at hle ⊢
      have heq : ((1 * ((v 2).1 - (v 0).1) + 0 * ((v 2).2 - (v 0).2)) / R) ^ 2 +
          ((-0 * ((v 2).1 - (v 0).1) + 1 * ((v 2).2 - (v 0).2)) / R) ^ 2 =
          (((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2) / R ^ 2 := by ring
      change ((1 * ((v 2).1 - (v 0).1) + 0 * ((v 2).2 - (v 0).2)) / R) ^ 2 +
          ((-0 * ((v 2).1 - (v 0).1) + 1 * ((v 2).2 - (v 0).2)) / R) ^ 2 ≤ 1
      rw [heq]
      exact (div_le_one (by positivity)).mpr hle
  let P₀ : ℝ := perimeter R R
  have hP₀_pos : 0 < P₀ := lt_of_lt_of_le (by positivity) (perimeter_ge_four_mul hRpos hRpos)
  let Δ : ℝ := |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
    ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hv)
  let W_bound := 1 + (P₀ / Δ) * (|(v 0).1| + |(v 0).2|)
  let B : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Icc (4 / P₀) (P₀ / Δ) ×ˢ Icc (-(P₀ / Δ)) (P₀ / Δ) ×ˢ
    Icc (4 / P₀) (P₀ / Δ) ×ˢ Icc (-W_bound) W_bound ×ˢ Icc (-W_bound) W_bound
  have hB_compact : IsCompact B :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  let mat : (ℝ × ℝ × ℝ × ℝ × ℝ) → Sym2 := fun x => ⟨x.1, x.2.1, x.2.2.1⟩
  let S₀ : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := B ∩ {x | (4 / P₀) ^ 2 ≤ x.1 * x.2.2.1 - x.2.1 ^ 2}
  have hS₀_closed_sub : IsClosed {x : ℝ × ℝ × ℝ × ℝ × ℝ | (4 / P₀) ^ 2 ≤ x.1 * x.2.2.1 - x.2.1 ^ 2} :=
    isClosed_le continuous_const (by fun_prop)
  have hS₀_compact : IsCompact S₀ := hB_compact.inter_right hS₀_closed_sub
  have hS₀_pos : ∀ x ∈ S₀, (mat x).isPosDef := fun x hx =>
    ⟨lt_of_lt_of_le (by positivity) hx.1.1.1, lt_of_lt_of_le (by positivity) hx.2⟩
  let perim5 : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ := fun x => (mat x).perim
  have hperim_cont : ContinuousOn perim5 S₀ := by
    have hinv : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
        (1 / (mat x).eig1, 1 / (mat x).eig2)) S₀ := by
      refine ContinuousOn.prodMk ?_ ?_
      · refine ContinuousOn.div continuousOn_const ?_ (fun x hx => ((mat x).eig1_pos (hS₀_pos x hx)).ne')
        have hc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (mat x).eig1) := by
          change Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (x.1 + x.2.2.1 +
            Real.sqrt ((x.1 - x.2.2.1) ^ 2 + 4 * x.2.1 ^ 2)) / 2)
          fun_prop
        exact hc.continuousOn
      · refine ContinuousOn.div continuousOn_const ?_ (fun x hx => ((mat x).eig2_pos (hS₀_pos x hx)).ne')
        have hc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (mat x).eig2) := by
          change Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (x.1 + x.2.2.1 -
            Real.sqrt ((x.1 - x.2.2.1) ^ 2 + 4 * x.2.1 ^ 2)) / 2)
          fun_prop
        exact hc.continuousOn
    have hmaps : MapsTo (fun x => (1 / (mat x).eig1, 1 / (mat x).eig2)) S₀ (Ioi 0 ×ˢ Ioi 0) :=
      fun x hx => ⟨one_div_pos.mpr ((mat x).eig1_pos (hS₀_pos x hx)),
        one_div_pos.mpr ((mat x).eig2_pos (hS₀_pos x hx))⟩
    have hcomp : ContinuousOn ((fun p : ℝ × ℝ => perimeter p.1 p.2) ∘
        (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (1 / (mat x).eig1, 1 / (mat x).eig2))) S₀ :=
      perimeter_continuousOn.comp hinv hmaps
    have heq : ((fun p : ℝ × ℝ => perimeter p.1 p.2) ∘
        (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => (1 / (mat x).eig1, 1 / (mat x).eig2))) = perim5 := by
      funext x
      dsimp [perim5, Sym2.perim, invPerim]
    exact heq ▸ hcomp
  let S : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    S₀ ∩ (⋂ i : Fin 3, {x | radiusSq ((mat x).apply (v i) - (x.2.2.2.1, x.2.2.2.2)) ≤ 1}) ∩
      {x | perim5 x ≤ P₀}
  have hS_compact : IsCompact S := by
    have henc_closed : IsClosed (⋂ i : Fin 3,
        {x : ℝ × ℝ × ℝ × ℝ × ℝ | radiusSq ((mat x).apply (v i) - (x.2.2.2.1, x.2.2.2.2)) ≤ 1}) := by
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      change Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
        (x.1 * (v i).1 + x.2.1 * (v i).2 - x.2.2.2.1) ^ 2 +
        (x.2.1 * (v i).1 + x.2.2.1 * (v i).2 - x.2.2.2.2) ^ 2)
      fun_prop
    have hperim_closed : IsClosed (S₀ ∩ perim5 ⁻¹' Iic P₀) :=
      hperim_cont.preimage_isClosed_of_isClosed hS₀_compact.isClosed (isClosed_Iic (a := P₀))
    have hS_eq : S = (S₀ ∩ perim5 ⁻¹' Iic P₀) ∩
        (⋂ i : Fin 3, {x | radiusSq ((mat x).apply (v i) - (x.2.2.2.1, x.2.2.2.2)) ≤ 1}) := by
      ext x
      simp only [S, mem_inter_iff, mem_preimage, mem_Iic]
      tauto
    have hS_closed : IsClosed S := hS_eq ▸ hperim_closed.inter henc_closed
    exact hS₀_compact.of_isClosed_subset hS_closed (fun x hx => hx.1.1)
  let tuple : Ellipse → (ℝ × ℝ × ℝ × ℝ × ℝ) := fun F =>
    ((toSym2 F).p, (toSym2 F).r, (toSym2 F).q, (toW F).1, (toW F).2)
  have htuple_mem : ∀ F : Ellipse, Encloses v F → perimeter F.a F.b ≤ P₀ → tuple F ∈ S := by
    intro F hFenc hFP
    have hb := encloses_param_bounds hFenc hFP hΔ
    refine ⟨⟨⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2.1⟩, ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩,
      abs_le.mp hb.2.2.2.2.2.2.2.1, abs_le.mp hb.2.2.2.2.2.2.2.2⟩,
      hb.2.2.2.2.2.2.1⟩, ?_⟩, ?_⟩
    · rw [mem_iInter]
      intro i
      change radiusSq ((toSym2 F).apply (v i) - toW F) ≤ 1
      rw [← radiusSq_coord_eq F (v i)]
      exact hFenc i
    · change (toSym2 F).perim ≤ P₀
      rw [toSym2_perim F]
      exact hFP
  have hx₀_mem : tuple E₀ ∈ S := htuple_mem E₀ hE₀_enc le_rfl
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS_compact.exists_isMinOn ⟨tuple E₀, hx₀_mem⟩
    (hperim_cont.mono (fun x hx => hx.1.1))
  have hx_pos : (mat x_min).isPosDef := hS₀_pos x_min hx_min_mem.1.1
  let E_min := ofSym2 (mat x_min) hx_pos (x_min.2.2.2.1, x_min.2.2.2.2)
  have hE_bij := ofSym2_toSym2_and_toW (mat x_min) hx_pos (x_min.2.2.2.1, x_min.2.2.2.2)
  have hE_perim : perimeter E_min.a E_min.b = perim5 x_min := by
    rw [← toSym2_perim E_min, hE_bij.1]
  refine ⟨E_min, ?_, ?_⟩
  · intro i
    have hi := mem_iInter.mp hx_min_mem.1.2 i
    change v i ∈ region E_min
    change radiusSq (coord E_min (v i)) ≤ 1
    rw [radiusSq_coord_eq, hE_bij.1, hE_bij.2]
    exact hi
  · intro F hFenc
    by_cases hFP : perimeter F.a F.b ≤ P₀
    · have hFmem := htuple_mem F hFenc hFP
      have hmin : perim5 x_min ≤ perim5 (tuple F) := hx_min hFmem
      have hFp : perim5 (tuple F) = perimeter F.a F.b := by
        change (toSym2 F).perim = perimeter F.a F.b
        exact toSym2_perim F
      linarith only [hE_perim, hFp, hmin]
    · push Not at hFP
      have hx_le : perim5 x_min ≤ P₀ := hx_min_mem.2
      linarith only [hE_perim, hx_le, hFP]

lemma least_unique_region {v : Triangle} {E F : Ellipse}
    (hE : Least v E) (hF : Least v F) : region F = region E := by
  let M₀ := toSym2 E
  let w₀ := toW E
  let M₁ := toSym2 F
  let w₁ := toW F
  have hM₀ : M₀.isPosDef := toSym2_isPosDef E
  have hM₁ : M₁.isPosDef := toSym2_isPosDef F
  have hP_eq : M₀.perim = M₁.perim := by
    rw [toSym2_perim E, toSym2_perim F]
    exact le_antisymm (hE.2 F hF.1) (hF.2 E hE.1)
  let M_mid : Sym2 := ⟨(1 - 1 / 2) * M₀.p + (1 / 2) * M₁.p,
    (1 - 1 / 2) * M₀.r + (1 / 2) * M₁.r, (1 - 1 / 2) * M₀.q + (1 / 2) * M₁.q⟩
  let w_mid : Point := ((w₀.1 + w₁.1) / 2, (w₀.2 + w₁.2) / 2)
  have hM_mid_pos : M_mid.isPosDef :=
    Sym2.isPosDef_convex hM₀ hM₁ (by norm_num) (by norm_num)
  have hM_eq : M₀ = M₁ := by
    by_contra hne
    have hmid_enc1 : ∀ i : Fin 3, radiusSq (M_mid.apply (v i) - w_mid) ≤ 1 := by
      intro i
      have hi0 : radiusSq (M₀.apply (v i) - w₀) ≤ 1 := by
        rw [← radiusSq_coord_eq E (v i)]; exact hE.1 i
      have hi1 : radiusSq (M₁.apply (v i) - w₁) ≤ 1 := by
        rw [← radiusSq_coord_eq F (v i)]; exact hF.1 i
      have heq_apply : M_mid.apply (v i) - w_mid =
          (((M₀.apply (v i) - w₀).1 + (M₁.apply (v i) - w₁).1) / 2,
           ((M₀.apply (v i) - w₀).2 + (M₁.apply (v i) - w₁).2) / 2) := by
        ext <;> dsimp [M_mid, w_mid, Sym2.apply] <;> ring
      rw [heq_apply]
      unfold radiusSq at hi0 hi1 ⊢
      dsimp only
      have hid : (((M₀.apply (v i) - w₀).1 + (M₁.apply (v i) - w₁).1) / 2) ^ 2 +
          (((M₀.apply (v i) - w₀).2 + (M₁.apply (v i) - w₁).2) / 2) ^ 2 ≤
          (((M₀.apply (v i) - w₀).1 ^ 2 + (M₀.apply (v i) - w₀).2 ^ 2) +
           ((M₁.apply (v i) - w₁).1 ^ 2 + (M₁.apply (v i) - w₁).2 ^ 2)) / 2 := by
        have hsq1 : 0 ≤ ((M₀.apply (v i) - w₀).1 - (M₁.apply (v i) - w₁).1) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((M₀.apply (v i) - w₀).2 - (M₁.apply (v i) - w₁).2) ^ 2 := sq_nonneg _
        linarith
      linarith
    let E_mid := ofSym2 M_mid hM_mid_pos w_mid
    have hbij := ofSym2_toSym2_and_toW M_mid hM_mid_pos w_mid
    have hE_mid_enc : Encloses v E_mid := by
      intro i
      change radiusSq (coord E_mid (v i)) ≤ 1
      rw [radiusSq_coord_eq, hbij.1, hbij.2]
      exact hmid_enc1 i
    have hle_perim : M₀.perim ≤ M_mid.perim := by
      have h1 := hE.2 E_mid hE_mid_enc
      rw [← toSym2_perim E, ← toSym2_perim E_mid, hbij.1] at h1
      exact h1
    have hlt_perim : M_mid.perim < M₀.perim := by
      have hsc := Sym2.perim_strict_convex hM₀ hM₁ (l := 1 / 2) (by norm_num) (by norm_num) hne
      change M_mid.perim < (1 - 1 / 2) * M₀.perim + 1 / 2 * M₁.perim at hsc
      linarith only [hsc, hP_eq]
    linarith only [hle_perim, hlt_perim]
  have hw_eq : w₀ = w₁ := by
    by_contra hw_ne
    have hr_pos : 0 < radiusSq (w₀ - w₁) := by
      unfold radiusSq
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      by_contra hle
      have h0 : (w₀.1 - w₁.1) ^ 2 + (w₀.2 - w₁.2) ^ 2 = 0 := by
        linarith only [hle, sq_nonneg (w₀.1 - w₁.1), sq_nonneg (w₀.2 - w₁.2)]
      have h1_sq : (w₀.1 - w₁.1) ^ 2 = 0 := by
        linarith only [h0, sq_nonneg (w₀.1 - w₁.1), sq_nonneg (w₀.2 - w₁.2)]
      have h2_sq : (w₀.2 - w₁.2) ^ 2 = 0 := by linarith only [h0, h1_sq]
      exact hw_ne (Prod.ext (eq_of_sub_eq_zero (sq_eq_zero_iff.mp h1_sq))
        (eq_of_sub_eq_zero (sq_eq_zero_iff.mp h2_sq)))
    have hmid_tight : ∀ i : Fin 3,
        radiusSq (M₀.apply (v i) - w_mid) ≤ 1 - radiusSq (w₀ - w₁) / 4 := by
      intro i
      have hi0 : radiusSq (M₀.apply (v i) - w₀) ≤ 1 := by
        rw [← radiusSq_coord_eq E (v i)]; exact hE.1 i
      have hi1 : radiusSq (M₀.apply (v i) - w₁) ≤ 1 := by
        rw [hM_eq]
        change radiusSq ((toSym2 F).apply (v i) - toW F) ≤ 1
        rw [← radiusSq_coord_eq F (v i)]
        exact hF.1 i
      have hid : radiusSq (M₀.apply (v i) - w_mid) =
          (radiusSq (M₀.apply (v i) - w₀) + radiusSq (M₀.apply (v i) - w₁)) / 2 -
          radiusSq (w₀ - w₁) / 4 := by
        unfold radiusSq
        dsimp [w_mid]
        ring
      linarith only [hi0, hi1, hid]
    let δ := min (1 / 2) (radiusSq (w₀ - w₁) / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let c := Real.sqrt (1 - δ)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_lt : c < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    let M_s : Sym2 := ⟨M₀.p / c, M₀.r / c, M₀.q / c⟩
    let w_s : Point := (w_mid.1 / c, w_mid.2 / c)
    have hM_s_pos : M_s.isPosDef := by
      refine ⟨div_pos hM₀.1 hc_pos, ?_⟩
      have hdet : M_s.p * M_s.q - M_s.r ^ 2 = (M₀.p * M₀.q - M₀.r ^ 2) / c ^ 2 := by
        dsimp [M_s]; ring
      rw [hdet]
      exact div_pos hM₀.2 (sq_pos_of_pos hc_pos)
    let E_s := ofSym2 M_s hM_s_pos w_s
    have hbij := ofSym2_toSym2_and_toW M_s hM_s_pos w_s
    have hE_s_enc : Encloses v E_s := by
      intro i
      change radiusSq (coord E_s (v i)) ≤ 1
      rw [radiusSq_coord_eq, hbij.1, hbij.2]
      have hscale : M_s.apply (v i) - w_s =
          ((M₀.apply (v i) - w_mid).1 / c, (M₀.apply (v i) - w_mid).2 / c) := by
        ext <;> dsimp [M_s, w_s, Sym2.apply] <;> ring
      rw [hscale]
      have hsq : radiusSq ((M₀.apply (v i) - w_mid).1 / c, (M₀.apply (v i) - w_mid).2 / c) =
          radiusSq (M₀.apply (v i) - w_mid) / c ^ 2 := by
        unfold radiusSq; dsimp; ring
      rw [hsq, div_le_one (sq_pos_of_pos hc_pos)]
      have hc2 : c ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
      have hleδ : δ ≤ radiusSq (w₀ - w₁) / 4 := min_le_right _ _
      linarith [hmid_tight i]
    have hperim_s : M_s.perim = c * M₀.perim := by
      have hdisc_s : M_s.disc = M₀.disc / c := by
        unfold Sym2.disc
        have hpoly : (M_s.p - M_s.q) ^ 2 + 4 * M_s.r ^ 2 =
            ((M₀.p - M₀.q) ^ 2 + 4 * M₀.r ^ 2) / c ^ 2 := by
          dsimp [M_s]; ring
        rw [hpoly, Real.sqrt_div (by positivity), Real.sqrt_sq hc_pos.le]
      have he1 : M_s.eig1 = M₀.eig1 / c := by
        unfold Sym2.eig1; rw [hdisc_s]; dsimp [M_s]; ring
      have he2 : M_s.eig2 = M₀.eig2 / c := by
        unfold Sym2.eig2; rw [hdisc_s]; dsimp [M_s]; ring
      unfold Sym2.perim invPerim
      have hr1 : 1 / (M₀.eig1 / c) = c * (1 / M₀.eig1) := by
        field_simp [hc_pos.ne', (M₀.eig1_pos hM₀).ne']
      have hr2 : 1 / (M₀.eig2 / c) = c * (1 / M₀.eig2) := by
        field_simp [hc_pos.ne', (M₀.eig2_pos hM₀).ne']
      rw [he1, he2, hr1, hr2, perimeter_scale hc_pos.le]
    have hle_perim : M₀.perim ≤ c * M₀.perim := by
      have h1 := hE.2 E_s hE_s_enc
      rw [← toSym2_perim E, ← toSym2_perim E_s, hbij.1, hperim_s] at h1
      exact h1
    have hM0_pos : 0 < M₀.perim := by
      rw [toSym2_perim E]
      linarith [perimeter_ge_four_mul E.a_pos E.b_pos, E.a_pos]
    nlinarith only [hle_perim, hM0_pos, hc_lt]
  ext p
  change radiusSq (coord F p) ≤ 1 ↔ radiusSq (coord E p) ≤ 1
  rw [radiusSq_coord_eq, radiusSq_coord_eq]
  change radiusSq (M₁.apply p - w₁) ≤ 1 ↔ radiusSq (M₀.apply p - w₀) ≤ 1
  rw [hM_eq, hw_eq]

end Section3

section Section4

def alignPoint (E : Ellipse) (p : Point) : Point :=
  ((p.1 - E.center.1) * Real.cos E.angle + (p.2 - E.center.2) * Real.sin E.angle,
   -(p.1 - E.center.1) * Real.sin E.angle + (p.2 - E.center.2) * Real.cos E.angle)

def unalignPoint (E : Ellipse) (q : Point) : Point :=
  (E.center.1 + q.1 * Real.cos E.angle - q.2 * Real.sin E.angle,
   E.center.2 + q.1 * Real.sin E.angle + q.2 * Real.cos E.angle)

def alignTriangle (E : Ellipse) (v : Triangle) : Triangle :=
  fun i => alignPoint E (v i)

def alignEllipse (E F : Ellipse) : Ellipse where
  center := alignPoint E F.center
  angle := F.angle - E.angle
  a := F.a
  b := F.b
  a_pos := F.a_pos
  b_pos := F.b_pos

def unalignEllipse (E G : Ellipse) : Ellipse where
  center := unalignPoint E G.center
  angle := G.angle + E.angle
  a := G.a
  b := G.b
  a_pos := G.a_pos
  b_pos := G.b_pos

def stdEllipse (E : Ellipse) : Ellipse where
  center := (0, 0)
  angle := 0
  a := E.a
  b := E.b
  a_pos := E.a_pos
  b_pos := E.b_pos

lemma alignPoint_unalignPoint (E : Ellipse) (q : Point) :
    alignPoint E (unalignPoint E q) = q := by
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  ext <;> dsimp [alignPoint, unalignPoint]
  · calc ((E.center.1 + q.1 * Real.cos E.angle - q.2 * Real.sin E.angle - E.center.1) *
          Real.cos E.angle +
          (E.center.2 + q.1 * Real.sin E.angle + q.2 * Real.cos E.angle - E.center.2) *
          Real.sin E.angle)
      _ = q.1 * (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = q.1 := by rw [hsc, mul_one]
  · calc (-(E.center.1 + q.1 * Real.cos E.angle - q.2 * Real.sin E.angle - E.center.1) *
          Real.sin E.angle +
          (E.center.2 + q.1 * Real.sin E.angle + q.2 * Real.cos E.angle - E.center.2) *
          Real.cos E.angle)
      _ = q.2 * (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = q.2 := by rw [hsc, mul_one]

lemma unalignPoint_alignPoint (E : Ellipse) (p : Point) :
    unalignPoint E (alignPoint E p) = p := by
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  ext <;> dsimp [alignPoint, unalignPoint]
  · calc (E.center.1 +
          ((p.1 - E.center.1) * Real.cos E.angle + (p.2 - E.center.2) * Real.sin E.angle) *
          Real.cos E.angle -
          (-(p.1 - E.center.1) * Real.sin E.angle + (p.2 - E.center.2) * Real.cos E.angle) *
          Real.sin E.angle)
      _ = E.center.1 + (p.1 - E.center.1) * (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = p.1 := by rw [hsc, mul_one]; ring
  · calc (E.center.2 +
          ((p.1 - E.center.1) * Real.cos E.angle + (p.2 - E.center.2) * Real.sin E.angle) *
          Real.sin E.angle +
          (-(p.1 - E.center.1) * Real.sin E.angle + (p.2 - E.center.2) * Real.cos E.angle) *
          Real.cos E.angle)
      _ = E.center.2 + (p.2 - E.center.2) * (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = p.2 := by rw [hsc, mul_one]; ring

lemma coord_alignEllipse (E F : Ellipse) (p : Point) :
    coord (alignEllipse E F) (alignPoint E p) = coord F p := by
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcos : Real.cos (F.angle - E.angle) =
      Real.cos F.angle * Real.cos E.angle + Real.sin F.angle * Real.sin E.angle :=
    Real.cos_sub F.angle E.angle
  have hsin : Real.sin (F.angle - E.angle) =
      Real.sin F.angle * Real.cos E.angle - Real.cos F.angle * Real.sin E.angle :=
    Real.sin_sub F.angle E.angle
  ext <;> dsimp [coord, alignEllipse, alignPoint]
  · rw [hcos, hsin]
    congr 1
    calc ((Real.cos F.angle * Real.cos E.angle + Real.sin F.angle * Real.sin E.angle) *
            ((p.1 - E.center.1) * Real.cos E.angle + (p.2 - E.center.2) * Real.sin E.angle -
              ((F.center.1 - E.center.1) * Real.cos E.angle + (F.center.2 - E.center.2) * Real.sin E.angle)) +
          (Real.sin F.angle * Real.cos E.angle - Real.cos F.angle * Real.sin E.angle) *
            (-(p.1 - E.center.1) * Real.sin E.angle + (p.2 - E.center.2) * Real.cos E.angle -
              (-(F.center.1 - E.center.1) * Real.sin E.angle + (F.center.2 - E.center.2) * Real.cos E.angle)))
      _ = (Real.cos F.angle * (p.1 - F.center.1) + Real.sin F.angle * (p.2 - F.center.2)) *
            (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = Real.cos F.angle * (p.1 - F.center.1) + Real.sin F.angle * (p.2 - F.center.2) := by
          rw [hsc, mul_one]
  · rw [hcos, hsin]
    congr 1
    calc (-(Real.sin F.angle * Real.cos E.angle - Real.cos F.angle * Real.sin E.angle) *
            ((p.1 - E.center.1) * Real.cos E.angle + (p.2 - E.center.2) * Real.sin E.angle -
              ((F.center.1 - E.center.1) * Real.cos E.angle + (F.center.2 - E.center.2) * Real.sin E.angle)) +
          (Real.cos F.angle * Real.cos E.angle + Real.sin F.angle * Real.sin E.angle) *
            (-(p.1 - E.center.1) * Real.sin E.angle + (p.2 - E.center.2) * Real.cos E.angle -
              (-(F.center.1 - E.center.1) * Real.sin E.angle + (F.center.2 - E.center.2) * Real.cos E.angle)))
      _ = (-Real.sin F.angle * (p.1 - F.center.1) + Real.cos F.angle * (p.2 - F.center.2)) *
            (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = -Real.sin F.angle * (p.1 - F.center.1) + Real.cos F.angle * (p.2 - F.center.2) := by
          rw [hsc, mul_one]

lemma coord_unalignEllipse (E G : Ellipse) (q : Point) :
    coord (unalignEllipse E G) (unalignPoint E q) = coord G q := by
  have hsc : Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcos : Real.cos (G.angle + E.angle) =
      Real.cos G.angle * Real.cos E.angle - Real.sin G.angle * Real.sin E.angle :=
    Real.cos_add G.angle E.angle
  have hsin : Real.sin (G.angle + E.angle) =
      Real.sin G.angle * Real.cos E.angle + Real.cos G.angle * Real.sin E.angle :=
    Real.sin_add G.angle E.angle
  ext <;> dsimp [coord, unalignEllipse, unalignPoint]
  · rw [hcos, hsin]
    congr 1
    calc ((Real.cos G.angle * Real.cos E.angle - Real.sin G.angle * Real.sin E.angle) *
            (E.center.1 + q.1 * Real.cos E.angle - q.2 * Real.sin E.angle -
              (E.center.1 + G.center.1 * Real.cos E.angle - G.center.2 * Real.sin E.angle)) +
          (Real.sin G.angle * Real.cos E.angle + Real.cos G.angle * Real.sin E.angle) *
            (E.center.2 + q.1 * Real.sin E.angle + q.2 * Real.cos E.angle -
              (E.center.2 + G.center.1 * Real.sin E.angle + G.center.2 * Real.cos E.angle)))
      _ = (Real.cos G.angle * (q.1 - G.center.1) + Real.sin G.angle * (q.2 - G.center.2)) *
            (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = Real.cos G.angle * (q.1 - G.center.1) + Real.sin G.angle * (q.2 - G.center.2) := by
          rw [hsc, mul_one]
  · rw [hcos, hsin]
    congr 1
    calc (-(Real.sin G.angle * Real.cos E.angle + Real.cos G.angle * Real.sin E.angle) *
            (E.center.1 + q.1 * Real.cos E.angle - q.2 * Real.sin E.angle -
              (E.center.1 + G.center.1 * Real.cos E.angle - G.center.2 * Real.sin E.angle)) +
          (Real.cos G.angle * Real.cos E.angle - Real.sin G.angle * Real.sin E.angle) *
            (E.center.2 + q.1 * Real.sin E.angle + q.2 * Real.cos E.angle -
              (E.center.2 + G.center.1 * Real.sin E.angle + G.center.2 * Real.cos E.angle)))
      _ = (-Real.sin G.angle * (q.1 - G.center.1) + Real.cos G.angle * (q.2 - G.center.2)) *
            (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) := by ring
      _ = -Real.sin G.angle * (q.1 - G.center.1) + Real.cos G.angle * (q.2 - G.center.2) := by
          rw [hsc, mul_one]

lemma coord_stdEllipse (E : Ellipse) (p : Point) :
    coord (stdEllipse E) (alignPoint E p) = coord E p := by
  ext <;> dsimp [coord, stdEllipse, alignPoint] <;>
    simp [Real.cos_zero, Real.sin_zero] <;> ring

lemma encloses_align (E F : Ellipse) (v : Triangle) :
    Encloses (alignTriangle E v) (alignEllipse E F) ↔ Encloses v F := by
  simp only [Encloses, alignTriangle]
  constructor <;> intro h i <;> have hi := h i <;> change radiusSq _ ≤ 1 at hi ⊢
  · rwa [coord_alignEllipse] at hi
  · rwa [coord_alignEllipse]

lemma encloses_unalign (E G : Ellipse) (v : Triangle) :
    Encloses v (unalignEllipse E G) ↔ Encloses (alignTriangle E v) G := by
  constructor
  · intro h i
    have hi := h i
    change radiusSq (coord (unalignEllipse E G) (v i)) ≤ 1 at hi
    rw [← unalignPoint_alignPoint E (v i), coord_unalignEllipse] at hi
    exact hi
  · intro h i
    change radiusSq (coord (unalignEllipse E G) (v i)) ≤ 1
    rw [← unalignPoint_alignPoint E (v i), coord_unalignEllipse]
    exact h i

lemma least_align (v : Triangle) (E : Ellipse) :
    Least (alignTriangle E v) (stdEllipse E) ↔ Least v E := by
  constructor
  · rintro ⟨hEnc, hMin⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hEnc i
      change radiusSq (coord (stdEllipse E) (alignPoint E (v i))) ≤ 1 at hi
      rw [coord_stdEllipse] at hi
      exact hi
    · intro F hF
      have hF' : Encloses (alignTriangle E v) (alignEllipse E F) :=
        (encloses_align E F v).mpr hF
      exact hMin (alignEllipse E F) hF'
  · rintro ⟨hEnc, hMin⟩
    refine ⟨?_, ?_⟩
    · intro i
      change radiusSq (coord (stdEllipse E) (alignPoint E (v i))) ≤ 1
      rw [coord_stdEllipse]
      exact hEnc i
    · intro G hG
      have hF : Encloses v (unalignEllipse E G) := (encloses_unalign E G v).mpr hG
      exact hMin (unalignEllipse E G) hF

lemma certificate_align (v : Triangle) (E : Ellipse) :
    Certificate (alignTriangle E v) (stdEllipse E) ↔ Certificate v E := by
  simp only [Certificate, alignTriangle, coord_stdEllipse]
  rfl

lemma toSym2_stdEllipse (E : Ellipse) :
    toSym2 (stdEllipse E) = ⟨1 / E.a, 0, 1 / E.b⟩ := by
  unfold toSym2 stdEllipse
  simp [Real.cos_zero, Real.sin_zero]

lemma toW_stdEllipse (E : Ellipse) :
    toW (stdEllipse E) = (0, 0) := by
  unfold toW stdEllipse Sym2.apply
  simp

lemma least_of_certificate {v : Triangle} {E : Ellipse}
    (hEnc : Encloses v E) (hCert : Certificate v E) : Least v E := by
  rw [← least_align v E]
  rw [← certificate_align v E] at hCert
  let v' := alignTriangle E v
  let E' := stdEllipse E
  have hEnc' : Encloses v' E' := by
    intro i
    change radiusSq (coord (stdEllipse E) (alignPoint E (v i))) ≤ 1
    rw [coord_stdEllipse]
    exact hEnc i
  refine ⟨hEnc', ?_⟩
  intro F hF
  have ha : 0 < E'.a := E'.a_pos
  have hb : 0 < E'.b := E'.b_pos
  let M₀ := toSym2 E'
  have hM₀_pos : M₀.isPosDef := toSym2_isPosDef E'
  have hM₀_eq : M₀ = ⟨1 / E'.a, 0, 1 / E'.b⟩ := toSym2_stdEllipse E
  let M₁ := toSym2 F
  let w₁ := toW F
  have hM₁_pos : M₁.isPosDef := toSym2_isPosDef F
  let H : Sym2 := ⟨M₁.p - M₀.p, M₁.r - M₀.r, M₁.q - M₀.q⟩
  let M : ℝ → Sym2 := fun t => ⟨1 / E'.a + t * H.p, t * H.r, 1 / E'.b + t * H.q⟩
  let D : ℝ := -(E'.a ^ 2 * axisSlope E'.a E'.b) * H.p - (E'.b ^ 2 * axisSlope E'.b E'.a) * H.q
  have hderiv : HasDerivAt (fun t => (M t).perim) D 0 :=
    hasDerivAt_sym2_perim_diag ha hb H
  have hM0_val : M 0 = M₀ := by
    rw [hM₀_eq]
    apply Sym2.ext <;> simp [M]
  have htend : Tendsto (fun t : ℝ => t⁻¹ * ((M t).perim - M₀.perim)) (𝓝[>] 0) (𝓝 D) := by
    have ht := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, zero_add, hM0_val] using ht
  have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      t⁻¹ * ((M t).perim - M₀.perim) ≤ M₁.perim - M₀.perim := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hMt_eq : M t = ⟨(1 - t) * M₀.p + t * M₁.p, (1 - t) * M₀.r + t * M₁.r,
        (1 - t) * M₀.q + t * M₁.q⟩ := by
      apply Sym2.ext <;> dsimp [M, H] <;> rw [hM₀_eq] <;> dsimp <;> ring
    have hconv : (M t).perim ≤ (1 - t) * M₀.perim + t * M₁.perim := by
      rw [hMt_eq]
      by_cases hne : M₀ = M₁
      · rw [← hne]
        have hstruct : (⟨(1 - t) * M₀.p + t * M₀.p, (1 - t) * M₀.r + t * M₀.r,
            (1 - t) * M₀.q + t * M₀.q⟩ : Sym2) = M₀ := by
          apply Sym2.ext <;> dsimp <;> ring
        change (⟨(1 - t) * M₀.p + t * M₀.p, (1 - t) * M₀.r + t * M₀.r,
            (1 - t) * M₀.q + t * M₀.q⟩ : Sym2).perim ≤ (1 - t) * M₀.perim + t * M₀.perim
        rw [hstruct]
        linarith only []
      · exact (Sym2.perim_strict_convex hM₀_pos hM₁_pos ht0 ht1 hne).le
    have hdiff : (M t).perim - M₀.perim ≤ t * (M₁.perim - M₀.perim) := by
      linarith only [hconv]
    have hinv : t⁻¹ * ((M t).perim - M₀.perim) ≤ t⁻¹ * (t * (M₁.perim - M₀.perim)) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht0.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hinv
    exact hinv
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * ((M t).perim - M₀.perim) ≤ M₁.perim - M₀.perim :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) hslope_le
  have hD_le : D ≤ M₁.perim - M₀.perim := le_of_tendsto htend hev
  let y : Fin 3 → Point := fun i => coord E' (v' i)
  let z : Fin 3 → Point := fun i => M₁.apply (v' i) - w₁
  have hy1 : ∀ i, (v' i).1 = E'.a * (y i).1 := by
    intro i
    dsimp [y, coord, E', stdEllipse]
    simp [Real.cos_zero, Real.sin_zero]
    field_simp [E.a_pos.ne']
  have hy2 : ∀ i, (v' i).2 = E'.b * (y i).2 := by
    intro i
    dsimp [y, coord, E', stdEllipse]
    simp [Real.cos_zero, Real.sin_zero]
    field_simp [E.b_pos.ne']
  obtain ⟨μ, hμ0, hμcs, hs1, hs2, hs12, hs11, hs22⟩ := hCert
  dsimp only at hμcs hs1 hs2 hs12 hs11 hs22
  change ∀ i, μ i * (radiusSq (y i) - 1) = 0 at hμcs
  change (∑ i, μ i * (y i).1) = 0 at hs1
  change (∑ i, μ i * (y i).2) = 0 at hs2
  change (∑ i, μ i * (y i).1 * (y i).2) = 0 at hs12
  change (∑ i, μ i * (y i).1 ^ 2) = E'.a * axisSlope E'.a E'.b at hs11
  change (∑ i, μ i * (y i).2 ^ 2) = E'.b * axisSlope E'.b E'.a at hs22
  have hterm_nonpos : ∀ i : Fin 3,
      μ i * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2)) ≤ 0 := by
    intro i
    have hzi : radiusSq (z i) ≤ 1 := by
      dsimp [z]; rw [← radiusSq_coord_eq F (v' i)]; exact hF i
    have hsq_nonneg : 0 ≤ ((z i).1 - (y i).1) ^ 2 + ((z i).2 - (y i).2) ^ 2 := by positivity
    have hid : 2 * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2)) =
        (radiusSq (z i) - 1) - (radiusSq (y i) - 1) -
        (((z i).1 - (y i).1) ^ 2 + ((z i).2 - (y i).2) ^ 2) := by
      unfold radiusSq; ring
    have hmul_id : 2 * (μ i * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2))) =
        μ i * (radiusSq (z i) - 1) - μ i * (radiusSq (y i) - 1) -
        μ i * (((z i).1 - (y i).1) ^ 2 + ((z i).2 - (y i).2) ^ 2) := by
      linear_combination μ i * hid
    have h1 : μ i * (radiusSq (z i) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hμ0 i) (by linarith only [hzi])
    have h2 : μ i * (radiusSq (y i) - 1) = 0 := hμcs i
    have h3 : 0 ≤ μ i * (((z i).1 - (y i).1) ^ 2 + ((z i).2 - (y i).2) ^ 2) :=
      mul_nonneg (hμ0 i) hsq_nonneg
    linarith only [hmul_id, h1, h2, h3]
  have hterm_eq : ∀ i : Fin 3,
      μ i * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2)) =
      E'.a * H.p * (μ i * (y i).1 ^ 2) + (E'.a + E'.b) * H.r * (μ i * (y i).1 * (y i).2) +
      E'.b * H.q * (μ i * (y i).2 ^ 2) - w₁.1 * (μ i * (y i).1) - w₁.2 * (μ i * (y i).2) := by
    intro i
    have hz1 : (z i).1 = M₁.p * (v' i).1 + M₁.r * (v' i).2 - w₁.1 := rfl
    have hz2 : (z i).2 = M₁.r * (v' i).1 + M₁.q * (v' i).2 - w₁.2 := rfl
    have hMp : M₁.p = 1 / E'.a + H.p := by dsimp [H]; rw [hM₀_eq]; dsimp; ring
    have hMr : M₁.r = H.r := by dsimp [H]; rw [hM₀_eq]; dsimp; ring
    have hMq : M₁.q = 1 / E'.b + H.q := by dsimp [H]; rw [hM₀_eq]; dsimp; ring
    rw [hz1, hz2, hMp, hMr, hMq, hy1 i, hy2 i]
    field_simp [ha.ne', hb.ne']
    ring
  have hsum_nonpos : ∑ i : Fin 3,
      μ i * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => hterm_nonpos i)
  have hsum_eq : ∑ i : Fin 3,
      μ i * ((y i).1 * ((z i).1 - (y i).1) + (y i).2 * ((z i).2 - (y i).2)) = -D := by
    simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs1, hs2, hs12, hs11, hs22]
    dsimp [D]
    ring
  have hD_nonneg : 0 ≤ D := by linarith only [hsum_nonpos, hsum_eq]
  have hP_le : M₀.perim ≤ M₁.perim := by linarith only [hD_nonneg, hD_le]
  rwa [toSym2_perim E', toSym2_perim F] at hP_le

private lemma two_point_cert_absurd {m1 m2 x1 y1 x2 y2 A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hs1 : m1 * x1 + m2 * x2 = 0)
    (hs2 : m1 * y1 + m2 * y2 = 0)
    (hs12 : m1 * x1 * y1 + m2 * x2 * y2 = 0)
    (hs11 : m1 * x1 ^ 2 + m2 * x2 ^ 2 = A)
    (hs22 : m1 * y1 ^ 2 + m2 * y2 ^ 2 = B) : False := by
  have hd1 : m1 * (x1 * y2 - x2 * y1) = 0 := by
    calc m1 * (x1 * y2 - x2 * y1)
      _ = (m1 * x1 + m2 * x2) * y2 - (m1 * y1 + m2 * y2) * x2 := by ring
      _ = 0 := by rw [hs1, hs2]; ring
  have hid : A * B - (m1 * x1 * y1 + m2 * x2 * y2) ^ 2 =
      (m1 * (x1 * y2 - x2 * y1)) * (m2 * (x1 * y2 - x2 * y1)) := by
    rw [← hs11, ← hs22]; ring
  rw [hs12, hd1] at hid
  have hAB : 0 < A * B := mul_pos hA hB
  linarith only [hid, hAB]

lemma boundary_of_certificate {v : Triangle} {E : Ellipse}
    (hCert : Certificate v E) : ∀ i, radiusSq (coord E (v i)) = 1 := by
  intro i₀
  by_contra hne
  obtain ⟨μ, _, hμcs, hs1, hs2, hs12, hs11, hs22⟩ := hCert
  dsimp only at hμcs hs1 hs2 hs12 hs11 hs22
  have hμi : μ i₀ = 0 :=
    (mul_eq_zero.mp (hμcs i₀)).resolve_right (sub_ne_zero.mpr hne)
  have hA : 0 < E.a * axisSlope E.a E.b :=
    mul_pos E.a_pos (axisSlope_pos E.a_pos E.b_pos)
  have hB : 0 < E.b * axisSlope E.b E.a :=
    mul_pos E.b_pos (axisSlope_pos E.b_pos E.a_pos)
  fin_cases i₀
  · have h0 : μ 0 = 0 := hμi
    simp only [Fin.sum_univ_three, h0, zero_mul, zero_add] at hs1 hs2 hs12 hs11 hs22
    exact two_point_cert_absurd hA hB hs1 hs2 hs12 hs11 hs22
  · have h1 : μ 1 = 0 := hμi
    simp only [Fin.sum_univ_three, h1, zero_mul, add_zero] at hs1 hs2 hs12 hs11 hs22
    exact two_point_cert_absurd hA hB hs1 hs2 hs12 hs11 hs22
  · have h2 : μ 2 = 0 := hμi
    simp only [Fin.sum_univ_three, h2, zero_mul, add_zero] at hs1 hs2 hs12 hs11 hs22
    exact two_point_cert_absurd hA hB hs1 hs2 hs12 hs11 hs22

end Section4

section Section5

lemma certificate_of_least {v : Triangle} {E : Ellipse}
    (hL : Least v E) : Certificate v E := by
  rw [← least_align v E] at hL
  rw [← certificate_align v E]
  let v' := alignTriangle E v
  let E' := stdEllipse E
  let a := E'.a
  let b := E'.b
  have ha : 0 < a := E'.a_pos
  have hb : 0 < b := E'.b_pos
  let y : Fin 3 → Point := fun i => coord E' (v' i)
  have hy_rad : ∀ i, radiusSq (y i) ≤ 1 := fun i => hL.1 i
  have hv1 : ∀ i, (v' i).1 = a * (y i).1 := by
    intro i
    dsimp [y, coord, E', stdEllipse, a]
    simp [Real.cos_zero, Real.sin_zero]
    field_simp [E.a_pos.ne']
  have hv2 : ∀ i, (v' i).2 = b * (y i).2 := by
    intro i
    dsimp [y, coord, E', stdEllipse, b]
    simp [Real.cos_zero, Real.sin_zero]
    field_simp [E.b_pos.ne']
  let gradP : Fin 5 → ℝ := ![a ^ 2 * axisSlope a b, 0, b ^ 2 * axisSlope b a, 0, 0]
  let g : Fin 3 → (Fin 5 → ℝ) := fun i =>
    ![a * (y i).1 ^ 2, (a + b) * (y i).1 * (y i).2, b * (y i).2 ^ 2, -(y i).1, -(y i).2]
  let K : Set (Fin 5 → ℝ) :=
    {z | ∃ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, radiusSq (y i) < 1 → μ i = 0) ∧
      z = ∑ i : Fin 3, μ i • g i}
  have hK_convex : Convex ℝ K := by
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ _
    obtain ⟨μ₁, hμ₁0, hμ₁cs, rfl⟩ := hz₁
    obtain ⟨μ₂, hμ₂0, hμ₂cs, rfl⟩ := hz₂
    refine ⟨fun i => t₁ * μ₁ i + t₂ * μ₂ i, ?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ht₁ (hμ₁0 i)) (mul_nonneg ht₂ (hμ₂0 i))
    · intro i hlt
      dsimp only
      rw [hμ₁cs i hlt, hμ₂cs i hlt, mul_zero, mul_zero, add_zero]
    · simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, smul_smul]
  have hK_closed : IsClosed K := by
    refine IsSeqClosed.isClosed ?_
    intro zn z hzn hz_lim
    choose μn hμ0 hμcs hzn_eq using hzn
    let s : ℕ → ℝ := fun n => zn n 0 / a + zn n 2 / b
    have hs_eq : ∀ n, s n = ∑ i : Fin 3, μn n i := by
      intro n
      have hs0 : zn n 0 = ∑ i : Fin 3, μn n i * (a * (y i).1 ^ 2) := by
        rw [hzn_eq n]
        simp [Finset.sum_apply, g]
      have hs2 : zn n 2 = ∑ i : Fin 3, μn n i * (b * (y i).2 ^ 2) := by
        rw [hzn_eq n]
        simp [Finset.sum_apply, g]
      have hterm : ∀ i : Fin 3,
          μn n i * (a * (y i).1 ^ 2) / a + μn n i * (b * (y i).2 ^ 2) / b = μn n i := by
        intro i
        rcases lt_or_eq_of_le (hy_rad i) with hlt | heq
        · rw [hμcs n i hlt]
          ring
        · have hrad : (y i).1 ^ 2 + (y i).2 ^ 2 = 1 := heq
          calc μn n i * (a * (y i).1 ^ 2) / a + μn n i * (b * (y i).2 ^ 2) / b
            _ = μn n i * ((y i).1 ^ 2 + (y i).2 ^ 2) := by field_simp [ha.ne', hb.ne']
            _ = μn n i := by rw [hrad, mul_one]
      calc s n
        _ = zn n 0 / a + zn n 2 / b := rfl
        _ = (∑ i : Fin 3, μn n i * (a * (y i).1 ^ 2)) / a +
            (∑ i : Fin 3, μn n i * (b * (y i).2 ^ 2)) / b := by rw [hs0, hs2]
        _ = ∑ i : Fin 3, (μn n i * (a * (y i).1 ^ 2) / a + μn n i * (b * (y i).2 ^ 2) / b) := by
            simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        _ = ∑ i : Fin 3, μn n i := by simp_rw [hterm]
    have hs_lim : Tendsto s atTop (𝓝 (z 0 / a + z 2 / b)) := by
      have h0 : Tendsto (fun n => zn n 0) atTop (𝓝 (z 0)) :=
        (continuous_apply (0 : Fin 5)).continuousAt.tendsto.comp hz_lim
      have h2 : Tendsto (fun n => zn n 2) atTop (𝓝 (z 2)) :=
        (continuous_apply (2 : Fin 5)).continuousAt.tendsto.comp hz_lim
      exact (h0.div_const a).add (h2.div_const b)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_lim 1 zero_lt_one
    let M : ℝ := (|z 0 / a + z 2 / b| + 1) + ∑ k ∈ Finset.range N, |s k|
    have hM_nonneg : 0 ≤ M := by positivity
    have hs_le : ∀ n, s n ≤ M := by
      intro n
      by_cases hn : n ≥ N
      · have hdist : |s n - (z 0 / a + z 2 / b)| < 1 := by simpa [Real.dist_eq] using hN n hn
        have hs_tail : s n ≤ |z 0 / a + z 2 / b| + 1 := by
          linarith only [(abs_lt.mp hdist).2, le_abs_self (z 0 / a + z 2 / b)]
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |s k| :=
          Finset.sum_nonneg (fun k _ => abs_nonneg _)
        dsimp [M]; linarith only [hs_tail, hsum_nonneg]
      · push Not at hn
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hsingle : |s n| ≤ ∑ k ∈ Finset.range N, |s k| :=
          Finset.single_le_sum (f := fun k => |s k|) (fun k _ => abs_nonneg _) hmem
        have h1 : s n ≤ |s n| := le_abs_self _
        have h2 : 0 ≤ |z 0 / a + z 2 / b| + 1 := by positivity
        dsimp [M]; linarith only [hsingle, h1, h2]
    have hbox : ∀ n, μn n ∈ Set.pi Set.univ (fun _ : Fin 3 => Icc (0 : ℝ) M) := by
      intro n i _
      refine ⟨hμ0 n i, ?_⟩
      have hle : μn n i ≤ ∑ j : Fin 3, μn n j :=
        Finset.single_le_sum (fun j _ => hμ0 n j) (Finset.mem_univ i)
      linarith only [hle, hs_eq n, hs_le n]
    obtain ⟨μ, hμ_mem, φ, hφ, hμ_lim⟩ :=
      (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)).tendsto_subseq hbox
    refine ⟨μ, fun i => (hμ_mem i (mem_univ i)).1, ?_, ?_⟩
    · intro i hlt
      have hi_lim : Tendsto (fun n => μn (φ n) i) atTop (𝓝 (μ i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hμ_lim
      have hi_const : (fun n => μn (φ n) i) = fun _ => 0 := by
        ext n; exact hμcs (φ n) i hlt
      rw [hi_const] at hi_lim
      exact tendsto_nhds_unique hi_lim tendsto_const_nhds
    · have hsum_lim : Tendsto (fun n => ∑ i : Fin 3, μn (φ n) i • g i) atTop
          (𝓝 (∑ i : Fin 3, μ i • g i)) := by
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        exact ((continuous_apply i).continuousAt.tendsto.comp hμ_lim).smul_const (g i)
      have hz_sub : Tendsto (fun n => ∑ i : Fin 3, μn (φ n) i • g i) atTop (𝓝 z) := by
        have hz_eq_sub : (fun n => ∑ i : Fin 3, μn (φ n) i • g i) = zn ∘ φ := by
          ext n k; exact congrFun (hzn_eq (φ n)).symm k
        rw [hz_eq_sub]
        exact hz_lim.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique hz_sub hsum_lim
  have hgrad_mem : gradP ∈ K := by
    by_contra hnot
    obtain ⟨f, u_sep, hfx, hfb⟩ := geometric_hahn_banach_point_closed hK_convex hK_closed hnot
    have hzero_mem : (0 : Fin 5 → ℝ) ∈ K :=
      ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
    have hu_neg : u_sep < 0 := by
      have h0 := hfb 0 hzero_mem
      rwa [map_zero] at h0
    have hf_grad_neg : f gradP < 0 := lt_trans hfx hu_neg
    let w : Fin 5 → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin 5 → ℝ, f x = ∑ k : Fin 5, x k * w k := by
      intro x
      have hx_expand : x = ∑ k : Fin 5, x k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_expand, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    have hfg_nonneg : ∀ i : Fin 3, radiusSq (y i) = 1 → 0 ≤ f (g i) := by
      intro i hact
      by_contra hneg
      push Not at hneg
      let t : ℝ := (|u_sep| + 1) / (-f (g i))
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith only [hneg])
      have hmem_t : t • g i ∈ K := by
        refine ⟨fun j => if j = i then t else 0, fun j => ?_, fun j hlt => ?_, ?_⟩
        · dsimp only; split_ifs <;> linarith only [ht_pos]
        · dsimp only; split_ifs with hj
          · exfalso; subst hj; linarith only [hact, hlt]
          · rfl
        · simp [Finset.sum_ite_eq']
      have h1 := hfb (t • g i) hmem_t
      have h2 : f (t • g i) = -(|u_sep| + 1) := by
        rw [map_smul, smul_eq_mul]
        dsimp [t]
        have hnz : (-f (g i)) ≠ 0 := by linarith only [hneg]
        calc ((|u_sep| + 1) / (-f (g i))) * f (g i)
          _ = -(((|u_sep| + 1) * (-f (g i))) / (-f (g i))) := by ring
          _ = -(|u_sep| + 1) := by rw [mul_div_cancel_right₀ _ hnz]
      have h3 : -(|u_sep| + 1) ≤ u_sep := by linarith only [neg_abs_le u_sep]
      linarith only [h1, h2, h3]
    let d : Fin 5 → ℝ := fun k => -w k
    let d_S : Fin 5 → ℝ := ![1 / a, 0, 1 / b, 0, 0]
    have hd_grad : 0 < ∑ k : Fin 5, gradP k * d k := by
      have h1 : ∑ k : Fin 5, gradP k * d k = -f gradP := by
        rw [hf_eq gradP, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [d]; ring
      linarith only [h1, hf_grad_neg]
    have hdS_grad : 0 < ∑ k : Fin 5, gradP k * d_S k := by
      have h1 : ∑ k : Fin 5, gradP k * d_S k = a * axisSlope a b + b * axisSlope b a := by
        rw [Fin.sum_univ_five]
        dsimp [gradP, d_S]
        field_simp [ha.ne', hb.ne']
        ring
      have hA : 0 < a * axisSlope a b := mul_pos ha (axisSlope_pos ha hb)
      have hB : 0 < b * axisSlope b a := mul_pos hb (axisSlope_pos hb ha)
      linarith only [h1, hA, hB]
    have hd_active : ∀ i : Fin 3, radiusSq (y i) = 1 → ∑ k : Fin 5, g i k * d k ≤ 0 := by
      intro i hact
      have h1 : ∑ k : Fin 5, g i k * d k = -f (g i) := by
        rw [hf_eq (g i), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [d]; ring
      linarith only [h1, hfg_nonneg i hact]
    have hdS_g : ∀ i : Fin 3, ∑ k : Fin 5, g i k * d_S k = radiusSq (y i) := by
      intro i
      rw [Fin.sum_univ_five]
      dsimp [g, d_S, radiusSq]
      field_simp [ha.ne', hb.ne']
      ring
    let ε : ℝ := (∑ k : Fin 5, gradP k * d k) / (2 * ∑ k : Fin 5, gradP k * d_S k)
    have hε : 0 < ε := div_pos hd_grad (mul_pos (by norm_num) hdS_grad)
    let d' : Fin 5 → ℝ := fun k => d k - ε * d_S k
    have hd'_grad : 0 < ∑ k : Fin 5, gradP k * d' k := by
      have h1 : ∑ k : Fin 5, gradP k * d' k = (∑ k : Fin 5, gradP k * d k) -
          ε * (∑ k : Fin 5, gradP k * d_S k) := by
        calc ∑ k : Fin 5, gradP k * d' k
          _ = ∑ k : Fin 5, (gradP k * d k - ε * (gradP k * d_S k)) := by
              refine Finset.sum_congr rfl fun k _ => by dsimp [d']; ring
          _ = (∑ k : Fin 5, gradP k * d k) - ε * (∑ k : Fin 5, gradP k * d_S k) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ε * (∑ k : Fin 5, gradP k * d_S k) = (∑ k : Fin 5, gradP k * d k) / 2 := by
        dsimp [ε]
        field_simp [hdS_grad.ne']
      linarith only [h1, h2, hd_grad]
    have hd'_active : ∀ i : Fin 3, radiusSq (y i) = 1 → ∑ k : Fin 5, g i k * d' k ≤ -ε := by
      intro i hact
      have h1 : ∑ k : Fin 5, g i k * d' k = (∑ k : Fin 5, g i k * d k) -
          ε * (∑ k : Fin 5, g i k * d_S k) := by
        calc ∑ k : Fin 5, g i k * d' k
          _ = ∑ k : Fin 5, (g i k * d k - ε * (g i k * d_S k)) := by
              refine Finset.sum_congr rfl fun k _ => by dsimp [d']; ring
          _ = (∑ k : Fin 5, g i k * d k) - ε * (∑ k : Fin 5, g i k * d_S k) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdS_g i, hact] at h1
      linarith only [h1, hd_active i hact]
    let M : ℝ → Sym2 := fun t => ⟨1 / a + t * d' 0, t * d' 1, 1 / b + t * d' 2⟩
    let u' : Point := (d' 3, d' 4)
    have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (M t).isPosDef := by
      have hp_cont : Continuous (fun t : ℝ => (M t).p) := by
        change Continuous (fun t : ℝ => 1 / a + t * d' 0); fun_prop
      have hdet_cont : Continuous (fun t : ℝ => (M t).p * (M t).q - (M t).r ^ 2) := by
        change Continuous (fun t : ℝ => (1 / a + t * d' 0) * (1 / b + t * d' 2) - (t * d' 1) ^ 2)
        fun_prop
      have hp0 : 0 < (M 0).p := by dsimp [M]; rw [zero_mul, add_zero]; exact one_div_pos.mpr ha
      have hdet0 : 0 < (M 0).p * (M 0).q - (M 0).r ^ 2 := by
        have heq : (M 0).p * (M 0).q - (M 0).r ^ 2 = (1 / a) * (1 / b) := by
          dsimp [M]; ring
        rw [heq]
        exact mul_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (M t).p :=
        nhdsWithin_le_nhds (hp_cont.continuousAt.tendsto (Ioi_mem_nhds hp0))
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (M t).p * (M t).q - (M t).r ^ 2 :=
        nhdsWithin_le_nhds (hdet_cont.continuousAt.tendsto (Ioi_mem_nhds hdet0))
      exact h1.and h2
    have henc_ev : ∀ i : Fin 3, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        radiusSq ((M t).apply (v' i) - (t * u'.1, t * u'.2)) ≤ 1 := by
      intro i
      let L : Point :=
        (a * (y i).1 * d' 0 + b * (y i).2 * d' 1 - d' 3,
         a * (y i).1 * d' 1 + b * (y i).2 * d' 2 - d' 4)
      have hrad_t : ∀ t : ℝ,
          radiusSq ((M t).apply (v' i) - (t * u'.1, t * u'.2)) =
          radiusSq (y i) + 2 * t * ((y i).1 * L.1 + (y i).2 * L.2) + t ^ 2 * radiusSq L := by
        intro t
        have hvec1 : ((M t).apply (v' i) - (t * u'.1, t * u'.2)).1 = (y i).1 + t * L.1 := by
          dsimp [Sym2.apply, M, u', L]
          rw [hv1 i, hv2 i]
          field_simp [ha.ne']
          ring
        have hvec2 : ((M t).apply (v' i) - (t * u'.1, t * u'.2)).2 = (y i).2 + t * L.2 := by
          dsimp [Sym2.apply, M, u', L]
          rw [hv1 i, hv2 i]
          field_simp [hb.ne']
          ring
        unfold radiusSq
        rw [hvec1, hvec2]
        ring
      have hlin : (y i).1 * L.1 + (y i).2 * L.2 = ∑ k : Fin 5, g i k * d' k := by
        rw [Fin.sum_univ_five]
        dsimp [g, L]
        ring
      rcases lt_or_eq_of_le (hy_rad i) with hlt | hact
      · have hcont : Continuous (fun t : ℝ => radiusSq ((M t).apply (v' i) - (t * u'.1, t * u'.2))) := by
          simp_rw [hrad_t]; fun_prop
        have h0 : radiusSq ((M 0).apply (v' i) - (0 * u'.1, 0 * u'.2)) < 1 := by
          rw [hrad_t 0]; simpa using hlt
        exact Filter.Eventually.mono
          (nhdsWithin_le_nhds (hcont.continuousAt.tendsto (Iio_mem_nhds h0))) (fun _ ht => ht.le)
      · let B : ℝ := 2 * ε / (radiusSq L + 1)
        have hL_nonneg : 0 ≤ radiusSq L := by unfold radiusSq; positivity
        have hB : 0 < B := div_pos (by linarith only [hε]) (by linarith only [hL_nonneg])
        have hmem : Ioo (0 : ℝ) B ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hB
        refine Filter.eventually_of_mem hmem fun t ht => ?_
        have ht0 : 0 < t := ht.1
        have htB : t < B := ht.2
        have hlin_le : (y i).1 * L.1 + (y i).2 * L.2 ≤ -ε := by
          rw [hlin]; exact hd'_active i hact
        have htL : t * radiusSq L ≤ 2 * ε := by
          have h1 : t * (radiusSq L + 1) < 2 * ε := (lt_div_iff₀ (by linarith only [hL_nonneg])).mp htB
          linarith only [h1, ht0]
        have hquad : t * (2 * ((y i).1 * L.1 + (y i).2 * L.2) + t * radiusSq L) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht0.le (by linarith only [hlin_le, htL])
        rw [hrad_t t, hact]
        linarith only [hquad]
    have hperim_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (M t).perim < (M 0).perim := by
      let H : Sym2 := ⟨d' 0, d' 1, d' 2⟩
      let D' : ℝ := -(a ^ 2 * axisSlope a b) * H.p - (b ^ 2 * axisSlope b a) * H.q
      have hD'_eq : D' = -(∑ k : Fin 5, gradP k * d' k) := by
        rw [Fin.sum_univ_five]
        dsimp [D', H, gradP]
        ring
      have hD'_neg : D' < 0 := by linarith only [hD'_eq, hd'_grad]
      have hderiv : HasDerivAt (fun t => (M t).perim) D' 0 :=
        hasDerivAt_sym2_perim_diag ha hb H
      have htend : Tendsto (fun t : ℝ => t⁻¹ * ((M t).perim - (M 0).perim)) (𝓝[>] 0) (𝓝 D') := by
        simpa [smul_eq_mul, zero_add] using hderiv.tendsto_slope_zero_right
      have hneg_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * ((M t).perim - (M 0).perim) < 0 :=
        htend.eventually_lt_const hD'_neg
      have ht_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
      exact (ht_pos.and hneg_slope).mono fun t ⟨ht0, hsl⟩ => by
        have h1 : (M t).perim - (M 0).perim < 0 := by
          by_contra hge
          push Not at hge
          have h2 : 0 ≤ t⁻¹ * ((M t).perim - (M 0).perim) :=
            mul_nonneg (inv_nonneg.mpr ht0.le) hge
          linarith only [hsl, h2]
        linarith only [h1]
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (M t).isPosDef ∧
        (∀ i : Fin 3, radiusSq ((M t).apply (v' i) - (t * u'.1, t * u'.2)) ≤ 1) ∧
        (M t).perim < (M 0).perim :=
      hpos_ev.and ((Filter.eventually_all.mpr henc_ev).and hperim_ev)
    obtain ⟨t, ht_pos, ht_enc, ht_perim⟩ := hall.exists
    let F := ofSym2 (M t) ht_pos (t * u'.1, t * u'.2)
    have hbij := ofSym2_toSym2_and_toW (M t) ht_pos (t * u'.1, t * u'.2)
    have hF_enc : Encloses v' F := by
      intro i
      change radiusSq (coord F (v' i)) ≤ 1
      rw [radiusSq_coord_eq F (v' i), hbij.1, hbij.2]
      exact ht_enc i
    have hM0_perim : (M 0).perim = perimeter E'.a E'.b := by
      have hM0_eq : M 0 = toSym2 E' := by
        rw [toSym2_stdEllipse E]
        apply Sym2.ext <;> simp [M, a, b, E', stdEllipse]
      rw [hM0_eq, toSym2_perim E']
    have hF_perim : perimeter F.a F.b < perimeter E'.a E'.b := by
      rw [← toSym2_perim F, hbij.1, ← hM0_perim]
      exact ht_perim
    have hle := hL.2 F hF_enc
    linarith only [hle, hF_perim]
  obtain ⟨μ, hμ0, hμcs, hgrad_eq⟩ := hgrad_mem
  refine ⟨μ, hμ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases lt_or_eq_of_le (hy_rad i) with hlt | heq
    · rw [hμcs i hlt, zero_mul]
    · rw [heq, sub_self, mul_zero]
  · have h3 : gradP 3 = (∑ i : Fin 3, μ i • g i) 3 := congrFun hgrad_eq 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, gradP] at h3
    dsimp at h3
    have hneg : -(∑ i : Fin 3, μ i * (y i).1) = 0 := by
      calc -(∑ i : Fin 3, μ i * (y i).1)
        _ = ∑ i : Fin 3, μ i * -(y i).1 := by rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
        _ = 0 := h3.symm
    linarith only [hneg]
  · have h4 : gradP 4 = (∑ i : Fin 3, μ i • g i) 4 := congrFun hgrad_eq 4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, gradP] at h4
    dsimp at h4
    have hneg : -(∑ i : Fin 3, μ i * (y i).2) = 0 := by
      calc -(∑ i : Fin 3, μ i * (y i).2)
        _ = ∑ i : Fin 3, μ i * -(y i).2 := by rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
        _ = 0 := h4.symm
    linarith only [hneg]
  · have h1 : gradP 1 = (∑ i : Fin 3, μ i • g i) 1 := congrFun hgrad_eq 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, gradP] at h1
    dsimp at h1
    have hfac : (a + b) * (∑ i : Fin 3, μ i * (y i).1 * (y i).2) = 0 := by
      calc (a + b) * (∑ i : Fin 3, μ i * (y i).1 * (y i).2)
        _ = ∑ i : Fin 3, μ i * ((a + b) * (y i).1 * (y i).2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := h1.symm
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith only [ha, hb])
  · have h0 : gradP 0 = (∑ i : Fin 3, μ i • g i) 0 := congrFun hgrad_eq 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, gradP] at h0
    dsimp at h0
    have hfac : a * (∑ i : Fin 3, μ i * (y i).1 ^ 2) = a * (a * axisSlope a b) := by
      calc a * (∑ i : Fin 3, μ i * (y i).1 ^ 2)
        _ = ∑ i : Fin 3, μ i * (a * (y i).1 ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = a ^ 2 * axisSlope a b := h0.symm
        _ = a * (a * axisSlope a b) := by ring
    exact mul_left_cancel₀ ha.ne' hfac
  · have h2 : gradP 2 = (∑ i : Fin 3, μ i • g i) 2 := congrFun hgrad_eq 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, gradP] at h2
    dsimp at h2
    have hfac : b * (∑ i : Fin 3, μ i * (y i).2 ^ 2) = b * (b * axisSlope b a) := by
      calc b * (∑ i : Fin 3, μ i * (y i).2 ^ 2)
        _ = ∑ i : Fin 3, μ i * (b * (y i).2 ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = b ^ 2 * axisSlope b a := h2.symm
        _ = b * (b * axisSlope b a) := by ring
    exact mul_left_cancel₀ hb.ne' hfac

end Section5

end

end OMA.S_mo_429112_Proof

theorem OMA.solution : type_of% @OMA.S_mo_429112.main := by
  intro v hv
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := OMA.S_mo_429112_Proof.exists_least hv
    exact ⟨E, hE, fun F hF => OMA.S_mo_429112_Proof.least_unique_region hE hF⟩
  · intro E
    exact ⟨fun hL => ⟨hL.1, OMA.S_mo_429112_Proof.certificate_of_least hL⟩,
      fun ⟨hEnc, hCert⟩ => OMA.S_mo_429112_Proof.least_of_certificate hEnc hCert⟩
  · intro E hL
    exact OMA.S_mo_429112_Proof.boundary_of_certificate (OMA.S_mo_429112_Proof.certificate_of_least hL)

