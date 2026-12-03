import OMAStatements.S_mo_186083
import Mathlib

open MeasureTheory Set

namespace OMA.Aux186083
open OMA.S_mo_186083

noncomputable def U (w t : ℝ) : ℝ := 1/2 * max 0 (1 - |t| / w)
noncomputable def Chi (t : ℝ) : ℝ := min 1 (max 0 (4 - |t|))
noncomputable def F (w t : ℝ) : ℝ := 1/2 + U w t - Chi t / 4

lemma U_nonneg (w t : ℝ) : 0 ≤ U w t := by unfold U; positivity
lemma U_le (w t : ℝ) (hw : 0 < w) : U w t ≤ 1/2 := by
  unfold U
  have : max 0 (1 - |t|/w) ≤ 1 := by
    apply max_le (by norm_num); have : 0 ≤ |t| / w := by positivity
    linarith
  linarith
lemma U_zero (w : ℝ) (hw : 0 < w) : U w 0 = 1/2 := by simp [U]
lemma U_far (w t : ℝ) (hw : 0 < w) (ht : w ≤ |t|) : U w t = 0 := by
  unfold U
  have : 1 - |t|/w ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hw]; linarith
  simp [this]
lemma U_lt (w t : ℝ) (hw : 0 < w) (ht : t ≠ 0) : U w t < 1/2 := by
  unfold U
  have : 0 < |t| / w := by positivity
  have : max 0 (1 - |t|/w) < 1 := max_lt (by norm_num) (by linarith)
  linarith
lemma Chi_nonneg (t : ℝ) : 0 ≤ Chi t := by unfold Chi; exact le_min (by norm_num) (le_max_left _ _)
lemma Chi_le (t : ℝ) : Chi t ≤ 1 := min_le_left _ _
lemma Chi_near (t : ℝ) (h : |t| ≤ 3) : Chi t = 1 := by
  unfold Chi
  have : 1 ≤ max 0 (4 - |t|) := le_max_of_le_right (by linarith)
  exact min_eq_left this
lemma Chi_far (t : ℝ) (h : 4 ≤ |t|) : Chi t = 0 := by
  unfold Chi
  have : max 0 (4 - |t|) = 0 := max_eq_left (by linarith)
  simp [this]
lemma F_cont (w : ℝ) : Continuous (F w) := by unfold F U Chi; fun_prop

lemma win_int (w x : ℝ) (hw : 0 < w) :
    ∫ y in (-1:ℝ)..1, U w (x - y) ≤ w := by
  have h1 : ∫ y in (-1:ℝ)..1, U w (x - y) ≤ ∫ y in (-1:ℝ)..1, (Set.Icc (x - w) (x + w)).indicator (fun _ => (1/2:ℝ)) y := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; unfold U; fun_prop
    · apply IntervalIntegrable.mono_fun' (g := fun _ => (1/2:ℝ)) intervalIntegrable_const
      · exact (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
      · filter_upwards with y
        by_cases hy : y ∈ Set.Icc (x - w) (x + w) <;> simp [hy]
    · intro y _
      by_cases hy : y ∈ Set.Icc (x - w) (x + w)
      · simp only [hy, Set.indicator_of_mem]; exact U_le w _ hw
      · simp only [hy, Set.indicator_of_notMem, not_false_eq_true]
        apply le_of_eq; apply U_far w _ hw
        simp only [Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy with hy | hy
        · apply le_trans _ (le_abs_self _); linarith
        · apply le_trans _ (neg_le_abs _); linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul]
  have : (MeasureTheory.volume.real (Set.Icc (x - w) (x + w) ∩ Set.Ioc (-1:ℝ) 1)) ≤ 2 * w := by
    calc _ ≤ MeasureTheory.volume.real (Set.Icc (x - w) (x + w)) :=
          MeasureTheory.measureReal_mono Set.inter_subset_left (by simp)
      _ = 2 * w := by rw [Real.volume_real_Icc]; ring_nf; rw [max_eq_left (by linarith)]
  rw [MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
  linarith

theorem mainaux : ∀ (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → (∀ y, 0 ≤ φ y) →
    (∀ y, y ∉ Icc (-1 : ℝ) 1 → φ y = 0) →
    (∫ y in (-1 : ℝ)..1, φ y) = 1 →
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x ≠ 0, f x < f 0) ∧
      ∃ u v : ℝ, u ≠ v ∧ (∀ x, mollify φ f x ≤ mollify φ f u) ∧
        (∀ x, mollify φ f x ≤ mollify φ f v) := by
  intro φ hφ h0 hsupp h1
  have hc : Continuous φ := hφ.continuous
  have h0' : ∀ y, 0 ≤ φ y := h0
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  have hφK : ∀ y ∈ Icc (-1:ℝ) 1, φ y ≤ K := fun y hy => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK y hy)
  set w : ℝ := 1 / (4 * (K + 1)) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 4 := by
    rw [hw, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hKw : K * w ≤ 1 / 4 := by
    rw [hw, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun y => φ y * g y) MeasureTheory.volume (-1) 1 :=
    fun g hg => (hc.mul hg).intervalIntegrable _ _
  have hhalf : ∫ y in (-1:ℝ)..1, φ y * (1/2) = 1/2 := by
    rw [intervalIntegral.integral_mul_const, h1]; ring
  have hfar : ∀ x : ℝ, 10 ≤ |x| → mollify φ (F w) x = 1/2 := by
    intro x hx
    unfold mollify
    rw [← hhalf]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    simp only
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    have hxy : 9 ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub x y; linarith
    unfold F
    rw [U_far w _ hw0 (by linarith), Chi_far _ (by linarith)]; ring
  have hle : ∀ x, mollify φ (F w) x ≤ 1/2 := by
    intro x
    unfold mollify
    by_cases hx : |x| ≤ 2
    · have hpt : ∀ y ∈ Set.uIcc (-1:ℝ) 1, φ y * F w (x - y) ≤ φ y * (1/4) + K * U w (x - y) := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num)] at hy
        have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
        have hxy : |x - y| ≤ 3 := by have := abs_sub x y; linarith
        have : F w (x - y) = 1/4 + U w (x - y) := by unfold F; rw [Chi_near _ hxy]; ring
        rw [this, mul_add]
        have := mul_le_mul_of_nonneg_right (hφK y hy) (U_nonneg w (x - y))
        linarith
      have hU : IntervalIntegrable (fun y => U w (x - y)) MeasureTheory.volume (-1) 1 :=
        (by unfold U; fun_prop : Continuous fun y => U w (x - y)).intervalIntegrable _ _
      calc ∫ y in (-1:ℝ)..1, φ y * F w (x - y)
          ≤ ∫ y in (-1:ℝ)..1, (φ y * (1/4) + K * U w (x - y)) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact hint _ ((F_cont w).comp (continuous_const.sub continuous_id))
            · exact (hc.mul continuous_const).intervalIntegrable _ _ |>.add (hU.const_mul K)
            · intro y hy; exact hpt y (by rw [Set.uIcc_of_le (by norm_num)]; exact hy)
        _ = 1/4 + K * ∫ y in (-1:ℝ)..1, U w (x - y) := by
            rw [intervalIntegral.integral_add (f := fun y => φ y * (1/4)) (g := fun y => K * U w (x - y)) ((hc.mul continuous_const).intervalIntegrable _ _) (hU.const_mul K),
              intervalIntegral.integral_mul_const, h1, intervalIntegral.integral_const_mul]; ring
        _ ≤ 1/2 := by
            have := win_int w x hw0
            nlinarith
    · push Not at hx
      rw [← hhalf]
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact hint _ ((F_cont w).comp (continuous_const.sub continuous_id))
      · exact (hc.mul continuous_const).intervalIntegrable _ _
      · intro y hy
        have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
        have hxy : 1 < |x - y| := by
          have := abs_sub_abs_le_abs_sub x y; linarith
        apply mul_le_mul_of_nonneg_left _ (h0' y)
        unfold F
        rw [U_far w _ hw0 (by linarith)]
        have := Chi_nonneg (x - y); linarith
  refine ⟨F w, F_cont w, ?_, ?_, 10, 11, by norm_num, ?_, ?_⟩
  · intro x; unfold F; have := U_nonneg w x; have := Chi_le x; linarith
  · intro x hx
    have h0v : F w 0 = 3/4 := by unfold F; rw [U_zero w hw0]; simp [Chi]; norm_num
    rw [h0v]; unfold F
    have hu := U_lt w x hw0 hx
    have := Chi_nonneg x
    by_cases hx3 : |x| ≤ 3
    · rw [Chi_near x hx3]; linarith
    · push Not at hx3
      rw [U_far w x hw0 (by linarith)]; linarith
  · intro x; rw [hfar 10 (by norm_num)]; exact hle x
  · intro x; rw [hfar 11 (by norm_num)]; exact hle x


end OMA.Aux186083

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := OMA.Aux186083.mainaux
