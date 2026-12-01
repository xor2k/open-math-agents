import OMAStatements.S_mo_417952

open Set Filter Topology
open scoped ComplexConjugate
open OMA.S_mo_417952

namespace OMA
namespace DiskFiber

noncomputable section

/-- Successive scales leave disjoint annuli around their squares. -/
private def scale : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => scale n ^ 4

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih => exact pow_pos ih _

private theorem scale_le (n : ℕ) : scale n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    have h : scale n ≤ 1 / 2 := ih.trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    have h3 : scale n ^ 3 ≤ 1 / 2 := by
      exact (pow_le_pow_left₀ (scale_pos n).le h 3).trans (by norm_num)
    rw [scale, pow_succ _ (n + 1)]
    calc
      scale n ^ 4 = scale n * scale n ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) :=
        mul_le_mul ih h3 (pow_nonneg (scale_pos n).le _) (by positivity)

private theorem scale_lt_one (n : ℕ) : scale n < 1 :=
  (scale_le n).trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

private theorem scale_anti : StrictAnti scale := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact pow_lt_pow_right_of_lt_one₀ (scale_pos n) (scale_lt_one n) (by omega : 1 < 4)
    |>.trans_eq (pow_one _)

private theorem summable_scale : Summable scale := by
  have h : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right (1 / 2)
  exact h.of_nonneg_of_le (fun n => (scale_pos n).le) scale_le

private def offset (z w : ℂ) : ℂ := 1 - (conj z) * w

private theorem offset_re_pos {z w : ℂ} (hz : ‖z‖ = 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < (offset z w).re := by
  have hnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h := Complex.re_le_norm (conj z * w)
  rw [norm_mul, Complex.norm_conj, hz, one_mul] at h
  change 0 < 1 - (conj z * w).re
  linarith

private theorem offset_self {z : ℂ} (hz : ‖z‖ = 1) : offset z z = 0 := by
  have h : conj z * z = (1 : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  simp [offset, h]

private theorem offset_diff (z : ℂ) : Differentiable ℂ (offset z) :=
  (differentiable_const (1 : ℂ)).sub ((differentiable_const (conj z)).mul differentiable_id)

private def step (t : ℝ) (v : ℂ) : ℂ := (t : ℂ) / ((t : ℂ) + v)

/-- A holomorphic peak at the positive real point `t` in the right half-plane. -/
private def bump (t : ℝ) (v : ℂ) : ℂ := 4 * step t v * (v / ((t : ℂ) + v))

private theorem denom_bounds {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : 0 ≤ v.re) :
    t ≤ ‖(t : ℂ) + v‖ ∧ ‖v‖ ≤ ‖(t : ℂ) + v‖ := by
  constructor
  · have h := Complex.re_le_norm ((t : ℂ) + v)
    simp only [Complex.add_re, Complex.ofReal_re] at h
    linarith
  · have h : ‖v‖ ^ 2 ≤ ‖(t : ℂ) + v‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      nlinarith [mul_nonneg ht.le hv, sq_nonneg t]
    nlinarith [norm_nonneg v, norm_nonneg ((t : ℂ) + v)]

private theorem denom_ne_zero {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : 0 ≤ v.re) :
    (t : ℂ) + v ≠ 0 := by
  exact norm_pos_iff.mp (ht.trans_le (denom_bounds ht hv).1)

private theorem step_bounds {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : 0 < v.re) :
    ‖step t v‖ ≤ 1 ∧ ‖step t v‖ ≤ t / ‖v‖ := by
  obtain ⟨h₁, h₂⟩ := denom_bounds ht hv.le
  rw [step, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact ⟨(div_le_one (ht.trans_le h₁)).mpr h₁, div_le_div_of_nonneg_left ht.le
    (hv.trans_le (Complex.re_le_norm v)) h₂⟩

private theorem bump_bounds {t : ℝ} (ht : 0 < t) {v : ℂ} (hv : 0 < v.re) :
    ‖bump t v‖ ≤ 4 ∧ ‖bump t v‖ ≤ 4 * (t / ‖v‖) ∧ ‖bump t v‖ ≤ 4 * (‖v‖ / t) := by
  obtain ⟨h₁, h₂⟩ := denom_bounds ht hv.le
  have hv₀ : 0 < ‖v‖ := hv.trans_le (Complex.re_le_norm v)
  have hs₁ : ‖step t v‖ ≤ 1 := (step_bounds ht hv).1
  have hs₂ : ‖step t v‖ ≤ t / ‖v‖ := (step_bounds ht hv).2
  have hd₁ : ‖v‖ / ‖(t : ℂ) + v‖ ≤ 1 := (div_le_one (ht.trans_le h₁)).2 h₂
  have hd₂ : ‖v‖ / ‖(t : ℂ) + v‖ ≤ ‖v‖ / t :=
    div_le_div_of_nonneg_left (norm_nonneg _) ht h₁
  rw [bump, norm_mul, norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
  rw [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul hs₁ hd₁ (by positivity) zero_le_one) (by norm_num : (0 : ℝ) ≤ 4)
  · simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul hs₂ hd₁ (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 4)
  · simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul hs₁ hd₂ (by positivity) zero_le_one) (by norm_num : (0 : ℝ) ≤ 4)

private theorem bump_at_scale {t : ℝ} (ht : 0 < t) : bump t (t : ℂ) = 1 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold bump step
  field_simp
  ring

private theorem step_diff {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ (fun w => step t (offset z w)) (Metric.ball 0 1) := by
  exact (differentiableOn_const (t : ℂ)).div
    ((differentiableOn_const (t : ℂ)).add (offset_diff z).differentiableOn)
    (fun w hw => denom_ne_zero ht (offset_re_pos hz hw).le)

private theorem bump_diff {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ (fun w => bump t (offset z w)) (Metric.ball 0 1) := by
  refine ((differentiableOn_const (4 : ℂ)).mul (step_diff hz ht)).mul ?_
  exact (offset_diff z).differentiableOn.div
    ((differentiableOn_const (t : ℂ)).add (offset_diff z).differentiableOn)
    (fun w hw => denom_ne_zero ht (offset_re_pos hz hw).le)

private def window (n : ℕ) (v : ℂ) : Prop :=
  scale n ^ 3 ≤ ‖v‖ ∧ ‖v‖ ≤ scale n

private theorem window_unique {v : ℂ} {m n : ℕ} (hm : window m v) (hn : window n v) :
    m = n := by
  have aux : ∀ {i j : ℕ}, window i v → window j v → ¬ i < j := by
    intro i j hi hj hij
    have h₁ : scale j ≤ scale (i + 1) := scale_anti.antitone (by omega)
    have h₂ : scale (i + 1) < scale i ^ 3 :=
      pow_lt_pow_right_of_lt_one₀ (scale_pos i) (scale_lt_one i) (by omega : 3 < 4)
    exact (not_lt_of_ge le_rfl) (hi.1.trans_lt ((hj.2.trans h₁).trans_lt h₂))
  exact le_antisymm (le_of_not_gt (aux hn hm)) (le_of_not_gt (aux hm hn))

private theorem window_at_scale (n : ℕ) : window n ((scale n ^ 2 : ℝ) : ℂ) := by
  rw [window, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ⟨(pow_lt_pow_right_of_lt_one₀ (scale_pos n) (scale_lt_one n)
    (by omega : 2 < 3)).le, (pow_lt_pow_right_of_lt_one₀ (scale_pos n) (scale_lt_one n)
    (by omega : 1 < 2)).le.trans_eq (pow_one _)⟩

private theorem bump_off_window {n : ℕ} {v : ℂ} (hv : 0 < v.re) (h : ¬window n v) :
    ‖bump (scale n ^ 2) v‖ ≤ 4 * scale n := by
  have hpos := scale_pos n
  have hv₀ := hv.trans_le (Complex.re_le_norm v)
  obtain ⟨_, hlarge, hsmall⟩ := bump_bounds (pow_pos hpos 2) hv
  rcases not_and_or.mp h with h | h
  · refine hsmall.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hpos 2)).2 ?_) (by norm_num))
    calc
      ‖v‖ ≤ scale n ^ 3 := le_of_lt (lt_of_not_ge h)
      _ = scale n * scale n ^ 2 := by ring
  · refine hlarge.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hv₀).2 ?_) (by norm_num))
    simpa [pow_two] using mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hpos.le

open scoped Classical in
private def kept (A : Set ℕ) (n : ℕ) (v : ℂ) : ℂ :=
  if n ∈ A ∧ window n v then bump (scale n ^ 2) v else 0

open scoped Classical in
private def omitted (n : ℕ) (v : ℂ) : ℝ :=
  if window n v then 0 else ‖bump (scale n ^ 2) v‖

/-- At most one summand is active at each point. -/
private def core (A : Set ℕ) (v : ℂ) : ℂ := ∑' n, kept A n v

/-- The discarded terms have a summable majorant and vanish at the origin. -/
private def residue (v : ℂ) : ℝ := ∑' n, omitted n v

private theorem omitted_nonneg (n : ℕ) (v : ℂ) : 0 ≤ omitted n v := by
  unfold omitted
  split <;> positivity

private theorem omitted_le {v : ℂ} (hv : 0 < v.re) (n : ℕ) :
    omitted n v ≤ 4 * scale n := by
  unfold omitted
  split
  · exact mul_nonneg (by norm_num) (scale_pos n).le
  · exact bump_off_window hv (by assumption)

private theorem summed_bound : Summable (fun n => 4 * scale n) :=
  summable_scale.mul_left 4

private theorem residue_nonneg (v : ℂ) : 0 ≤ residue v :=
  tsum_nonneg (fun n => omitted_nonneg n v)

private theorem residue_le {v : ℂ} (hv : 0 < v.re) :
    residue v ≤ ∑' n, 4 * scale n := by
  have hs := summed_bound.of_nonneg_of_le (fun n => omitted_nonneg n v) (omitted_le hv)
  exact hs.tsum_le_tsum (omitted_le hv) summed_bound

private theorem residue_tendsto {α : Type*} {l : Filter α} {v : α → ℂ}
    (hv : Tendsto v l (𝓝 0)) (hr : ∀ᶠ x in l, 0 < (v x).re) :
    Tendsto (fun x => residue (v x)) l (𝓝 0) := by
  have ht (n : ℕ) : Tendsto (fun x => omitted n (v x)) l (𝓝 0) := by
    apply squeeze_zero' (g := fun x => 4 * (‖v x‖ / scale n ^ 2))
      (Eventually.of_forall fun x => omitted_nonneg n (v x))
    · filter_upwards [hr] with x hx
      unfold omitted
      split
      · positivity
      · exact (bump_bounds (pow_pos (scale_pos n) 2) hx).2.2
    · simpa using (hv.norm.div_const (scale n ^ 2)).const_mul (4 : ℝ)
  simpa only [residue, tsum_zero] using
    (tendsto_tsum_of_dominated_convergence summed_bound ht
      (hr.mono fun x hx n => by rw [Real.norm_of_nonneg (omitted_nonneg n (v x))]; exact omitted_le hx n))

open scoped Classical in
private theorem kept_else_zero (A : Set ℕ) {v : ℂ} {n : ℕ} (hn : window n v)
    {m : ℕ} (hm : m ≠ n) : kept A m v = 0 := by
  simp [kept, show ¬window m v from fun h => hm (window_unique h hn)]

open scoped Classical in
private theorem core_eq (A : Set ℕ) {v : ℂ} {n : ℕ} (hn : window n v) :
    core A v = if n ∈ A then bump (scale n ^ 2) v else 0 := by
  rw [core, tsum_eq_single n (fun m hm => kept_else_zero A hn hm)]
  simp [kept, hn]

open scoped Classical in
private theorem core_eq_zero (A : Set ℕ) {v : ℂ} (hn : ∀ n, ¬window n v) :
    core A v = 0 := by simp [core, kept, hn]

open scoped Classical in
private theorem core_bound (A : Set ℕ) {v : ℂ} (hv : 0 < v.re) : ‖core A v‖ ≤ 4 := by
  by_cases h : ∃ n, window n v
  · obtain ⟨n, hn⟩ := h
    rw [core_eq A hn]
    split
    · exact (bump_bounds (pow_pos (scale_pos n) 2) hv).1
    · simp
  · simp [core_eq_zero A (not_exists.mp h)]

open scoped Classical in
private def term (A : Set ℕ) (n : ℕ) (v : ℂ) : ℂ :=
  if n ∈ A then bump (scale n ^ 2) v else 0

private def series (A : Set ℕ) (v : ℂ) : ℂ := ∑' n, term A n v

open scoped Classical in
private theorem term_diff_le (A : Set ℕ) (n : ℕ) (v : ℂ) :
    ‖term A n v - kept A n v‖ ≤ omitted n v := by
  by_cases hn : window n v <;> by_cases ha : n ∈ A <;>
    simp [term, kept, omitted, hn, ha]

open scoped Classical in
private theorem series_core_bound (A : Set ℕ) {v : ℂ} (hv : 0 < v.re) :
    ‖series A v - core A v‖ ≤ residue v := by
  have hnorm : Summable (fun n => ‖term A n v - kept A n v‖) :=
    summed_bound.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (term_diff_le A n v).trans (omitted_le hv n))
  have hk : Summable (fun n => kept A n v) := by
    by_cases h : ∃ n, window n v
    · obtain ⟨n, hn⟩ := h
      exact summable_of_ne_finset_zero (s := {n}) fun m hm =>
        kept_else_zero A hn (by simpa using hm)
    · exact summable_of_ne_finset_zero (s := ∅) fun n _ => by
        simp [kept, not_exists.mp h]
  have he : Summable (fun n => omitted n v) :=
    summed_bound.of_nonneg_of_le (fun n => omitted_nonneg n v) (omitted_le hv)
  have heq : series A v = (∑' n, (term A n v - kept A n v)) + core A v := by
    unfold core
    rw [← hnorm.of_norm.tsum_add hk]
    simp [series]
  rw [heq, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => term_diff_le A n v) he)

private def bound : ℝ := 4 + ∑' n, 4 * scale n

private theorem series_bound (A : Set ℕ) {v : ℂ} (hv : 0 < v.re) : ‖series A v‖ ≤ bound :=
  calc
    ‖series A v‖ = ‖(series A v - core A v) + core A v‖ := by rw [sub_add_cancel]
    _ ≤ ‖series A v - core A v‖ + ‖core A v‖ := norm_add_le _ _
    _ ≤ bound := by
      unfold bound
      rw [add_comm (4 : ℝ)]
      exact add_le_add ((series_core_bound A hv).trans (residue_le hv)) (core_bound A hv)

open scoped Classical in
private theorem series_diff (A : Set ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    DifferentiableOn ℂ (fun w => series A (offset z w)) (Metric.ball 0 1) := by
  intro w hw
  let δ := ‖offset z w‖ / 2
  have hδ : 0 < δ := half_pos ((offset_re_pos hz hw).trans_le (Complex.re_le_norm _))
  let D := Metric.ball (0 : ℂ) 1 ∩ {y | δ < ‖offset z y‖}
  have hwD : w ∈ D := ⟨hw, half_lt_self ((offset_re_pos hz hw).trans_le (Complex.re_le_norm _))⟩
  have hD : IsOpen D := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (offset_diff z).continuous.norm)
  have hb : Summable (fun n => (4 / δ) * scale n) := summable_scale.mul_left _
  have hd : DifferentiableOn ℂ (fun y => series A (offset z y)) D := by
    refine Complex.differentiableOn_tsum_of_summable_norm hb (fun n => ?_) hD (fun n y hy => ?_)
    · by_cases hn : n ∈ A
      · simpa only [term, if_pos hn] using (bump_diff hz (pow_pos (scale_pos n) 2)).mono inter_subset_left
      · simpa only [term, if_neg hn] using (differentiableOn_const (0 : ℂ) :
          DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) D)
    · by_cases hn : n ∈ A
      · rw [term, if_pos hn]
        have hv : δ < ‖offset z y‖ := hy.2
        calc
          _ ≤ 4 * (scale n ^ 2 / ‖offset z y‖) :=
            (bump_bounds (pow_pos (scale_pos n) 2) (offset_re_pos hz hy.1)).2.1
          _ ≤ 4 * (scale n / δ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div₀ (scale_pos n).le
              ((pow_lt_pow_right_of_lt_one₀ (scale_pos n) (scale_lt_one n)
                (by omega : 1 < 2)).trans_eq (pow_one _)).le hδ hv.le
          _ = _ := by ring
      · simp only [term, if_neg hn, norm_zero]
        exact mul_nonneg (by positivity) (scale_pos n).le
  exact (hd.differentiableAt (hD.mem_nhds hwD)).differentiableWithinAt

private def holomorphic (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (C : ℝ) (hC : ∀ w : Disk, ‖F w‖ ≤ C) : Hinf :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun w : Disk => F w)
      (continuousOn_iff_continuous_domRestrict.mp hF.continuousOn) C hC,
    ⟨F, hF, fun _ => rfl⟩⟩

private def peakSeries (A : Set ℕ) {z : ℂ} (hz : ‖z‖ = 1) : Hinf :=
  holomorphic (fun w => series A (offset z w)) (series_diff A hz) bound
    (fun w => series_bound A (offset_re_pos hz w.property))

open scoped Classical in
private theorem core_mul_eq_zero {A B : Set ℕ} {v : ℂ}
    (h : ∀ n ∈ A ∩ B, ¬window n v) : core A v * core B v = 0 := by
  by_cases hv : ∃ n, window n v
  · obtain ⟨n, hn⟩ := hv
    rw [core_eq A hn, core_eq B hn]
    by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [ha, hb]
    exact (h n ⟨ha, hb⟩ hn).elim
  · simp [core_eq_zero A (not_exists.mp hv)]

private theorem series_mul_tendsto {A B : Set ℕ} (hAB : (A ∩ B).Finite) :
    Tendsto (fun v => series A v * series B v) (𝓝[{v : ℂ | 0 < v.re}] 0) (𝓝 0) := by
  let l := 𝓝[{v : ℂ | 0 < v.re}] (0 : ℂ)
  have hr : ∀ᶠ v in l, 0 < v.re := self_mem_nhdsWithin
  have hv : Tendsto (fun v : ℂ => v) l (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := hAB.bddAbove
  have hsmall : ∀ᶠ v in l, ‖v‖ < scale N ^ 3 := by
    exact (Metric.tendsto_nhds.mp hv _ (pow_pos (scale_pos N) 3)).mono fun v h => by
      simpa only [dist_zero_right] using h
  have hc : ∀ᶠ v in l, core A v * core B v = 0 := hsmall.mono fun v hs => by
    apply core_mul_eq_zero
    intro n hn hw
    have hle : scale N ^ 3 ≤ scale n ^ 3 :=
      pow_le_pow_left₀ (scale_pos N).le (scale_anti.antitone (hN hn)) _
    exact (hs.not_ge (hle.trans hw.1))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he := residue_tendsto hv hr
  apply squeeze_zero' (g := fun v => residue v * bound + 4 * residue v)
    (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [hr, hc] with v hvr hvc
    have heq : series A v * series B v =
        (series A v - core A v) * series B v + core A v * (series B v - core B v) := by
      linear_combination hvc
    rw [heq]
    calc
      _ ≤ ‖(series A v - core A v) * series B v‖ +
          ‖core A v * (series B v - core B v)‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul]
        exact add_le_add
          (mul_le_mul (series_core_bound A hvr) (series_bound B hvr)
            (norm_nonneg _) (residue_nonneg _))
          (mul_le_mul (core_bound A hvr) (series_core_bound B hvr) (norm_nonneg _) (by norm_num))
  · simpa only [zero_mul, mul_zero, add_zero] using
      (he.mul_const bound).add (he.const_mul (4 : ℝ))

private def cutoff {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) : Hinf :=
  holomorphic (fun w => step t (offset z w)) (step_diff hz ht) 1
    (fun w => (step_bounds ht (offset_re_pos hz w.property)).1)

private theorem fiber_cutoff {ι : Hinf}
    (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) (φ : fiber ι z) {t : ℝ} (ht : 0 < t) :
    φ.val (cutoff hz ht) = 1 := by
  let C := algebraMap ℂ Hinf
  have hid : (C (t : ℂ) + (C 1 - C (conj z) * ι)) * cutoff hz ht = C (t : ℂ) := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro w
    change ((t : ℂ) + (1 - conj z * (ι : BoundedContinuousFunction Disk ℂ) w)) *
      step t (offset z w) = (t : ℂ)
    rw [hι]
    change ((t : ℂ) + offset z w) * ((t : ℂ) / ((t : ℂ) + offset z w)) = (t : ℂ)
    field_simp [denom_ne_zero ht (offset_re_pos hz w.property).le]
  have hφ : φ.val ι = z := φ.property
  have he := congrArg (fun x : Hinf => φ.val x) hid
  change φ.val ((algebraMap ℂ Hinf (t : ℂ) +
    (algebraMap ℂ Hinf 1 - algebraMap ℂ Hinf (conj z) * ι)) * cutoff hz ht) =
      φ.val (algebraMap ℂ Hinf (t : ℂ)) at he
  simp only [map_mul, map_add, map_sub, AlgHomClass.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, hφ] at he
  have hz' : 1 - conj z * z = 0 := offset_self hz
  rw [hz', add_zero] at he
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact mul_left_cancel₀ ht' (he.trans (mul_one _).symm)

/-- The normalized rational cutoffs force boundary-vanishing functions to vanish on the fiber. -/
private theorem fiber_vanish {ι : Hinf}
    (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) (φ : fiber ι z) (f : Hinf)
    (hf : ∀ ε > 0, ∃ δ > 0, ∀ w : Disk, ‖offset z w‖ < δ →
      ‖(f : BoundedContinuousFunction Disk ℂ) w‖ < ε) : φ.val f = 0 := by
  by_contra hn
  let L := ‖WeakDual.CharacterSpace.toCLM φ.val‖
  let ε := ‖φ.val f‖ / (L + 1)
  have hL : 0 ≤ L := norm_nonneg (WeakDual.CharacterSpace.toCLM φ.val)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hn) (by linarith)
  obtain ⟨δ, hδ, hclose⟩ := hf ε hε
  let t := δ * ε / (‖f‖ + 1)
  have ht : 0 < t := div_pos (mul_pos hδ hε) (by positivity)
  have hnorm : ‖cutoff hz ht * f‖ ≤ ε := by
    change ‖((cutoff hz ht * f : Hinf) : BoundedContinuousFunction Disk ℂ)‖ ≤ ε
    apply (BoundedContinuousFunction.norm_le hε.le).2
    intro w
    change ‖step t (offset z w) * (f : BoundedContinuousFunction Disk ℂ) w‖ ≤ ε
    rw [norm_mul]
    obtain ⟨h₁, h₂⟩ := step_bounds ht (offset_re_pos hz w.property)
    by_cases hw : ‖offset z w‖ < δ
    · simpa only [one_mul] using mul_le_mul h₁ (hclose w hw).le (norm_nonneg _) zero_le_one
    · have hstep : ‖step t (offset z w)‖ ≤ ε / (‖f‖ + 1) := by
        calc
          _ ≤ t / ‖offset z w‖ := h₂
          _ ≤ t / δ := div_le_div_of_nonneg_left ht.le hδ (le_of_not_gt hw)
          _ = _ := by
            change (δ * ε / (‖f‖ + 1)) / δ = ε / (‖f‖ + 1)
            rw [div_right_comm, mul_div_cancel_left₀ _ hδ.ne']
      have hfw : ‖(f : BoundedContinuousFunction Disk ℂ) w‖ ≤ ‖f‖ + 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm _ w).trans (by change ‖f‖ ≤ ‖f‖ + 1; linarith)
      calc
        _ ≤ (ε / (‖f‖ + 1)) * (‖f‖ + 1) :=
          mul_le_mul hstep hfw (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  have hval : φ.val (cutoff hz ht * f) = φ.val f := by
    rw [map_mul, fiber_cutoff hι hz φ ht, one_mul]
  have hle : ‖φ.val f‖ ≤ L * ε := by
    rw [← hval]
    exact (ContinuousLinearMap.le_opNorm (WeakDual.CharacterSpace.toCLM φ.val) _).trans
      (mul_le_mul_of_nonneg_left hnorm hL)
  have heq : ε * (L + 1) = ‖φ.val f‖ := div_mul_cancel₀ _ (by linarith)
  nlinarith

private theorem peakSeries_mul_zero {ι : Hinf}
    (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) (φ : fiber ι z) {A B : Set ℕ}
    (hAB : (A ∩ B).Finite) : φ.val (peakSeries A hz) * φ.val (peakSeries B hz) = 0 := by
  rw [← map_mul]
  apply fiber_vanish hι hz φ
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp (series_mul_tendsto hAB) ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hp := h (offset_re_pos hz w.property) (by simpa only [dist_zero_right] using hw)
  change ‖series A (offset z w) * series B (offset z w)‖ < ε
  simpa only [dist_zero_right] using hp

private def radial {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : Disk :=
  ⟨((1 - scale n ^ 2 : ℝ) : ℂ) * z, by
    have h₀ : 0 < scale n ^ 2 := pow_pos (scale_pos n) 2
    have h₁ : scale n ^ 2 < 1 := pow_lt_one₀ (scale_pos n).le (scale_lt_one n) (by omega)
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith⟩

private theorem radial_offset {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    offset z (radial hz n) = ((scale n ^ 2 : ℝ) : ℂ) := by
  have h : conj z * z = 1 := (sub_eq_zero.mp (offset_self hz)).symm
  change 1 - conj z * ((((1 - scale n ^ 2 : ℝ) : ℂ)) * z) = ((scale n ^ 2 : ℝ) : ℂ)
  rw [mul_left_comm, h, mul_one]
  push_cast
  ring

private theorem radial_tendsto {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n => (radial hz n : ℂ)) atTop (𝓝 z) := by
  have hscale : Tendsto (fun n => ((scale n ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have hpow : Tendsto (fun n => scale n ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using summable_scale.tendsto_atTop_zero.pow 2
    change Tendsto ((fun x : ℝ => (x : ℂ)) ∘ fun n => scale n ^ 2) atTop (𝓝 0)
    simpa only [Complex.ofReal_zero] using hc.tendsto.comp hpow
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub hscale |>.mul_const z
  simpa [radial] using h

private theorem radial_series_tendsto (A : Set ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n => series A (offset z (radial hz n))) (atTop ⊓ 𝓟 A) (𝓝 1) := by
  let l := atTop ⊓ 𝓟 A
  have hv : Tendsto (fun n => offset z (radial hz n)) l (𝓝 0) := by
    have h := ((offset_diff z).continuous.continuousAt.tendsto.comp (radial_tendsto hz)).mono_left
      (show l ≤ (atTop : Filter ℕ) from inf_le_left)
    change Tendsto (offset z ∘ fun n => (radial hz n : ℂ)) l (𝓝 0)
    simpa only [offset_self hz] using h
  have he := residue_tendsto hv
    (Eventually.of_forall fun n => offset_re_pos hz (radial hz n).property)
  have hmem : ∀ᶠ n in l, n ∈ A :=
    (show ∀ᶠ n in 𝓟 A, n ∈ A by simp).filter_mono inf_le_right
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp he ε hε, hmem] with n hn ha
  have hc : core A (offset z (radial hz n)) = 1 := by
    rw [radial_offset hz n, core_eq A (window_at_scale n), if_pos ha,
      bump_at_scale (pow_pos (scale_pos n) 2)]
  rw [dist_eq_norm, ← hc]
  exact (series_core_bound A (offset_re_pos hz (radial hz n).property)).trans_lt
    (by simpa only [dist_zero_right, Real.norm_of_nonneg (residue_nonneg _)] using hn)

private def pointEval (w : Disk) : Hinf →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ w).comp Hinf.toSubmodule.subtypeL

private def weakEval (w : Disk) : WeakDual ℂ Hinf := pointEval w

private theorem pointEval_norm (w : Disk) : ‖pointEval w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact BoundedContinuousFunction.norm_coe_le_norm (f : BoundedContinuousFunction Disk ℂ) w

private theorem weakEval_mem (w : Disk) : weakEval w ∈ WeakDual.characterSpace ℂ Hinf := by
  rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
  exact ⟨rfl, fun _ _ => rfl⟩

/-- Radial evaluations along the chosen indices have a cluster character with peak value one. -/
private theorem peakSeries_has_one {ι : Hinf}
    (hι : ∀ w : Disk, (ι : BoundedContinuousFunction Disk ℂ) w = (w : ℂ))
    {z : ℂ} (hz : ‖z‖ = 1) {A : Set ℕ} (hA : A.Infinite) :
    ∃ φ : fiber ι z, φ.val (peakSeries A hz) = 1 := by
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ Hinf) 1 ∩
    WeakDual.characterSpace ℂ Hinf
  have hK : IsCompact K := (WeakDual.isCompact_closedBall _ _).inter_right
    WeakDual.CharacterSpace.isClosed
  have heval (w : Disk) : weakEval w ∈ K := by
    refine ⟨?_, weakEval_mem w⟩
    change pointEval w ∈ Metric.closedBall (0 : Hinf →L[ℂ] ℂ) 1
    exact Metric.mem_closedBall.mpr ((dist_zero_right (pointEval w)).trans_le (pointEval_norm w))
  have : (atTop ⊓ 𝓟 A).NeBot := Nat.cofinite_eq_atTop ▸ hA.cofinite_inf_principal_neBot
  have hm : map (fun n => weakEval (radial hz n)) (atTop ⊓ 𝓟 A) ≤ 𝓟 K := by
    rw [le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun n => heval (radial hz n)
  obtain ⟨ψ, hψ, hcl⟩ := hK.exists_mapClusterPt hm
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hcoord : ψ ι = z := by
    apply tendsto_nhds_unique ((WeakDual.eval_continuous ι).continuousAt.tendsto.comp ht)
    have hrad := (radial_tendsto hz).mono_left (hU.trans inf_le_left)
    exact hrad.congr fun n => (hι (radial hz n)).symm
  have hpeak : ψ (peakSeries A hz) = 1 := by
    apply tendsto_nhds_unique ((WeakDual.eval_continuous (peakSeries A hz)).continuousAt.tendsto.comp ht)
    exact (radial_series_tendsto A hz).mono_left hU
  exact ⟨⟨⟨ψ, hψ.2⟩, hcoord⟩, hpeak⟩

private def initialWord (a : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun k : Fin n => a k)

/-- Distinct infinite binary sequences have only finitely many common prefixes. -/
private def codes (a : ℕ → Bool) : Set ℕ :=
  range (fun n => Encodable.encode (initialWord a n))

private theorem codes_infinite (a : ℕ → Bool) : (codes a).Infinite := by
  apply infinite_range_of_injective
  intro m n h
  simpa [initialWord] using congrArg List.length (Encodable.encode_injective h)

private theorem codes_inter_finite {a b : ℕ → Bool} (hab : a ≠ b) :
    (codes a ∩ codes b).Finite := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ b k := by
    by_contra! h
    exact hab (funext h)
  apply ((finite_Iic k).image (fun n => Encodable.encode (initialWord a n))).subset
  rintro i ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hlist := Encodable.encode_injective (hm.trans hn.symm)
  have hmn : m = n := by simpa [initialWord] using congrArg List.length hlist
  subst n
  refine ⟨m, ?_, hm⟩
  change m ≤ k
  by_contra! h
  have hget := congrArg (fun l : List Bool => l[k]?) hlist
  apply hk
  simpa only [initialWord, List.getElem?_ofFn, dif_pos h, Option.some.injEq] using hget

end
end DiskFiber
end OMA

open OMA.DiskFiber in
theorem OMA.solution : type_of% @OMA.S_mo_417952.main := by
  intro ι hι z hz hsep
  let : TopologicalSpace.SeparableSpace (fiber ι z) := hsep
  let U (a : ℕ → Bool) : Set (fiber ι z) :=
    {φ | φ.val (peakSeries (codes a) hz) ≠ 0}
  have hopen (a : ℕ → Bool) : IsOpen (U a) := by
    have hc : Continuous (fun φ : fiber ι z => φ.val (peakSeries (codes a) hz)) :=
      (WeakDual.eval_continuous _).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (isClosed_eq hc continuous_const).isOpen_compl
  have hnonempty (a : ℕ → Bool) : (U a).Nonempty := by
    obtain ⟨φ, hφ⟩ := peakSeries_has_one hι hz (codes_infinite a)
    exact ⟨φ, by change φ.val (peakSeries (codes a) hz) ≠ 0; rw [hφ]; exact one_ne_zero⟩
  have hdisjoint : Pairwise (Function.onFun Disjoint U) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro φ ha hb
    exact (mul_ne_zero ha hb) (peakSeries_mul_zero hι hz φ (codes_inter_finite hab))
  let : Countable (ℕ → Bool) := hdisjoint.countable_of_isOpen_disjoint hopen hnonempty
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
  exact Bool.not_ne_self (f n n) ((congrFun hn n).symm)

