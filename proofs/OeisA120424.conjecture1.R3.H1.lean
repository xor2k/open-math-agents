import OMAReductions.R_OeisA120424_conjecture1_R3
import Mathlib

/-! The two return maps preserve `[-1, 1]` and contract distances there.
The successive differences of the averages are bounded by a geometric sequence. -/

open Filter
open scoped Topology

section

open private modelStates from OMAReductions.R_OeisA120424_conjecture1_R3

private noncomputable def returnOne (x : ℝ) : ℝ := -x / 2

private noncomputable def returnThree (x : ℝ) : ℝ := (2 - x) / (16 + x)

private theorem returnOne_mem ⦃x : ℝ⦄ (hx : |x| ≤ 1) : |returnOne x| ≤ 1 := by
  rw [returnOne, abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith

private theorem returnThree_mem ⦃x : ℝ⦄ (hx : |x| ≤ 1) : |returnThree x| ≤ 1 := by
  have hl := (abs_le.mp hx).1
  have hpos : 0 < 16 + x := by linarith
  rw [returnThree, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem returnOne_dist (x y : ℝ) :
    |returnOne x - returnOne y| = (1 / 2) * |x - y| := by
  rw [show returnOne x - returnOne y = -(x - y) / 2 by
    unfold returnOne
    ring]
  rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  ring

private theorem returnThree_dist ⦃x y : ℝ⦄ (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |returnThree x - returnThree y| ≤ (1 / 2) * |x - y| := by
  have hx' : 15 ≤ 16 + x := by linarith [(abs_le.mp hx).1]
  have hy' : 15 ≤ 16 + y := by linarith [(abs_le.mp hy).1]
  have hxp : 0 < 16 + x := by linarith
  have hyp : 0 < 16 + y := by linarith
  have hden := mul_pos hxp hyp
  have hden_lb : 225 ≤ (16 + x) * (16 + y) := calc
    (225 : ℝ) = 15 * 15 := by norm_num
    _ ≤ _ := mul_le_mul hx' hy' (by norm_num) hxp.le
  have hcoeff : 18 / ((16 + x) * (16 + y)) ≤ 1 / 2 :=
    (div_le_iff₀ hden).mpr (by linarith)
  calc
    |returnThree x - returnThree y| =
        |(-18) * (x - y) / ((16 + x) * (16 + y))| := by
      congr 1
      unfold returnThree
      field_simp [hxp.ne', hyp.ne']
      ring
    _ = (18 / ((16 + x) * (16 + y))) * |x - y| := by
      norm_num [abs_div, abs_mul, abs_of_pos hden, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

private noncomputable def average (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  ((modelStates n).map g).sum / (2 : ℝ) ^ n

private theorem average_zero (g : ℝ → ℝ) : average 0 g = g 0 := by
  simp [average, modelStates]

private theorem average_succ (n : ℕ) (g : ℝ → ℝ) :
    average (n + 1) g = (average n (g ∘ returnOne) + average n (g ∘ returnThree)) / 2 := by
  simp only [average, modelStates, List.map_append, List.sum_append, List.map_map,
    pow_succ, ← add_div, div_div]
  rfl

private theorem abs_average_sub_average_le (a b c d : ℝ) :
    |(a + b) / 2 - (c + d) / 2| ≤ (|a - c| + |b - d|) / 2 := by
  rw [← sub_div, show a + b - (c + d) = (a - c) + (b - d) by ring,
    abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- Averaging after a return composes the observable with a contraction. -/
private theorem average_step (n : ℕ) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ ⦃x y : ℝ⦄, |x| ≤ 1 → |y| ≤ 1 → |g x - g y| ≤ C * |x - y|)
    (hC : 0 ≤ C) :
    |average n g - average (n + 1) g| ≤ C * (1 / 2 : ℝ) ^ n := by
  induction n generalizing g C with
  | zero =>
    simp only [average_succ, average_zero, pow_zero, mul_one, Function.comp_apply]
    have hz : |(0 : ℝ)| ≤ 1 := by norm_num
    have hbase {x : ℝ} (hx : |x| ≤ 1) : |g 0 - g x| ≤ C :=
      (hg hz hx).trans (by simpa only [zero_sub, abs_neg] using mul_le_of_le_one_right hC hx)
    have h := abs_average_sub_average_le (g 0) (g 0) (g (returnOne 0)) (g (returnThree 0))
    rw [show (g 0 + g 0) / 2 = g 0 by ring] at h
    linarith only [h, hbase (returnOne_mem hz), hbase (returnThree_mem hz)]
  | succ n ih =>
    have hcomp (r : ℝ → ℝ)
        (hr : ∀ ⦃x : ℝ⦄, |x| ≤ 1 → |r x| ≤ 1)
        (hd : ∀ ⦃x y : ℝ⦄, |x| ≤ 1 → |y| ≤ 1 → |r x - r y| ≤ (1 / 2) * |x - y|) :
        |average n (g ∘ r) - average (n + 1) (g ∘ r)| ≤ C * (1 / 2) * (1 / 2) ^ n := by
      apply ih ?_ (mul_nonneg hC (by norm_num))
      intro x y hx hy
      change |g (r x) - g (r y)| ≤ C * (1 / 2) * |x - y|
      rw [mul_assoc]
      exact (hg (hr hx) (hr hy)).trans (mul_le_mul_of_nonneg_left (hd hx hy) hC)
    have hOne := hcomp returnOne returnOne_mem (fun {x y} _ _ => (returnOne_dist x y).le)
    have hThree := hcomp returnThree returnThree_mem returnThree_dist
    rw [average_succ (n + 1), average_succ n]
    refine (abs_average_sub_average_le _ _ _ _).trans ?_
    calc
      _ ≤ (C * (1 / 2) * (1 / 2) ^ n + C * (1 / 2) * (1 / 2) ^ n) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hOne hThree) (by norm_num)
      _ = _ := by
        rw [pow_succ]
        ring

private theorem le_average (n : ℕ) {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ x : ℝ, |x| ≤ 1 → c ≤ g x) : c ≤ average n g := by
  induction n generalizing g with
  | zero =>
    rw [average_zero]
    exact hg 0 (by norm_num)
  | succ n ih =>
    rw [average_succ]
    have hOne := ih (g := g ∘ returnOne) (fun x hx => hg _ (returnOne_mem hx))
    have hThree := ih (g := g ∘ returnThree) (fun x hx => hg _ (returnThree_mem hx))
    linarith only [hOne, hThree]

private theorem log_sub_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Real.log u - Real.log v ≤ |u - v| := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  calc
    Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu'.ne' hv'.ne').symm
    _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    _ = (u - v) / v := by rw [sub_div, div_self hv'.ne']
    _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv'.le
    _ ≤ _ := div_le_self (abs_nonneg _) hv

private noncomputable def logGain (x : ℝ) : ℝ := Real.log ((16 + x) / 6)

private theorem logGain_dist ⦃x y : ℝ⦄ (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |logGain x - logGain y| ≤ 1 * |x - y| := by
  rw [one_mul]
  have h (z : ℝ) (hz : |z| ≤ 1) : 1 ≤ (16 + z) / 6 := by linarith [(abs_le.mp hz).1]
  have hxy := log_sub_le (h x hx) (h y hy)
  have hyx := log_sub_le (h y hy) (h x hx)
  have hd : |(16 + x) / 6 - (16 + y) / 6| ≤ |x - y| := by
    rw [show (16 + x) / 6 - (16 + y) / 6 = (x - y) / 6 by ring,
      abs_div, abs_of_nonneg (by norm_num : 0 ≤ (6 : ℝ))]
    exact div_le_self (abs_nonneg _) (by norm_num)
  rw [abs_sub_comm ((16 + y) / 6) ((16 + x) / 6)] at hyx
  unfold logGain
  exact abs_le.mpr ⟨by linarith only [hyx.trans hd], hxy.trans hd⟩

private theorem logGain_lower {x : ℝ} (hx : |x| ≤ 1) :
    Real.log (15 / 6) ≤ logGain x :=
  Real.log_le_log (by norm_num) (by linarith [(abs_le.mp hx).1])

theorem OMA.solution : OMA.R_OeisA120424_conjecture1_R3.H1 := by
  change ∃ γ : ℝ, 0 < γ ∧ Tendsto (fun n => average n logGain) atTop (𝓝 γ)
  have hCauchy : CauchySeq (fun n => average n logGain) :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => by
      rw [Real.dist_eq]
      exact average_step n logGain_dist (by norm_num)
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hlower : Real.log (15 / 6) ≤ γ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hγ fun n =>
      le_average n fun _ hx => logGain_lower hx
  exact ⟨γ, (Real.log_pos (by norm_num)).trans_le hlower, hγ⟩

end
