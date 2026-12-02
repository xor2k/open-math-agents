import OMAStatements.S_oeis_a030797
import Mathlib

open Filter Topology

namespace A030797H
open OMA.S_oeis_a030797

lemma step_pos {y : ℝ} (hy : 0 < y) : 0 < step y := by
  unfold step; positivity

lemma step_ge {L y : ℝ} (hL : 0 < L) (hLL : L * Real.log L = 1) (hy : 1 ≤ y) : L ≤ step y := by
  unfold step
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [abs_of_nonneg hl, le_div_iff₀ (by linarith)]
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < y) hL)
  rw [Real.log_div (by linarith) hL.ne'] at h
  have h2 : L * (Real.log y - Real.log L) ≤ L * (y / L - 1) := mul_le_mul_of_nonneg_left h hL.le
  have h3 : L * (y / L) = y := by field_simp
  nlinarith

lemma step_le {L y : ℝ} (hL : 1 ≤ L) (hLL : L * Real.log L = 1) (hy : L ≤ y) : step y ≤ y := by
  unfold step
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hl, div_le_iff₀ (by linarith)]
  have : L * Real.log L ≤ y * Real.log y :=
    mul_le_mul hy (Real.log_le_log (by linarith) hy) (Real.log_nonneg hL) (by linarith)
  nlinarith

lemma step_small {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : y + y ^ 2 ≤ step y := by
  unfold step
  have hl : Real.log y < 0 := Real.log_neg h0 h1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at h
  rw [abs_of_neg hl, le_div_iff₀ (by linarith)]
  have h2 : (y + y ^ 2) * (1 + -Real.log y) ≤ (y + y ^ 2) * (y⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (y + y ^ 2) * y⁻¹ = 1 + y := by field_simp
  linarith

lemma step_cont {l : ℝ} (hl : 0 < l) : ContinuousAt step l := by
  unfold step
  apply ContinuousAt.div (by fun_prop)
  · exact continuousAt_const.add ((Real.continuousAt_log hl.ne').abs)
  · positivity

end A030797H

open A030797H OMA.S_oeis_a030797 in
theorem OMA.solution : type_of% @OMA.S_oeis_a030797.main := by
  intro x hx _
  -- L from IVT
  obtain ⟨L, hLmem, hLL⟩ : ∃ L ∈ Set.Icc (1:ℝ) 2, L * Real.log L = 1 := by
    have hc : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc 1 2) := by
      apply ContinuousOn.mul continuousOn_id
      exact Real.continuousOn_log.mono (fun t ht => by simp at ht ⊢; linarith [ht.1])
    have h2 := Real.log_two_gt_d9
    have := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc
    exact this ⟨by norm_num, by show (1:ℝ) ≤ 2 * Real.log 2; linarith⟩
  have hL1 : 1 < L := by
    rcases eq_or_lt_of_le hLmem.1 with h | h
    · rw [← h] at hLL; norm_num at hLL
    · exact h
  have hpos : ∀ n, 0 < sequence x n := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => exact step_pos ih
  -- phase 1
  have hgrow : ∀ n : ℕ, 1 ≤ sequence x n ∨ x + n * x ^ 2 ≤ sequence x n := by
    intro n; induction n with
    | zero => right; simp [OMA.S_oeis_a030797.sequence]
    | succ n ih =>
      show 1 ≤ step (sequence x n) ∨ x + ((n:ℕ) + 1 : ℕ) * x ^ 2 ≤ step (sequence x n)
      by_cases h1 : 1 ≤ sequence x n
      · left; linarith [step_ge (by linarith) hLL h1]
      · rcases ih with ih | ih
        · exact absurd ih h1
        right
        push Not at h1
        have hs := step_small (hpos n) h1
        have hxle : x ≤ sequence x n := by nlinarith [sq_nonneg x, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have : x ^ 2 ≤ (sequence x n) ^ 2 := by nlinarith
        push_cast
        nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ sequence x N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x ^ 2)
    refine ⟨N, ?_⟩
    rcases hgrow N with h | h
    · exact h
    · have hx2 : 0 < x ^ 2 := by positivity
      have : 1 < N * x ^ 2 := by rwa [div_lt_iff₀ hx2] at hN
      linarith
  -- phase 2
  set y : ℕ → ℝ := fun n => sequence x (n + (N + 1)) with hy
  have hyrec : ∀ n, y (n + 1) = step (y n) := by
    intro n; simp only [hy]; rw [show n + 1 + (N + 1) = (n + (N + 1)) + 1 by omega]; rfl
  have hyL : ∀ n, L ≤ y n := by
    intro n; induction n with
    | zero => simp only [hy, zero_add]; exact step_ge (by linarith) hLL hN
    | succ n ih => rw [hyrec]; exact step_ge (by linarith) hLL (by linarith)
  have hanti : Antitone y := by
    apply antitone_nat_of_succ_le
    intro n; rw [hyrec]; exact step_le hL1.le hLL (hyL n)
  have hbdd : BddBelow (Set.range y) := ⟨L, by rintro _ ⟨n, rfl⟩; exact hyL n⟩
  have hT := tendsto_atTop_ciInf hanti hbdd
  set l := ⨅ n, y n
  have hlL : L ≤ l := le_ciInf hyL
  have hl0 : 0 < l := by linarith
  have h1 : Tendsto (fun n => step (y n)) atTop (𝓝 (step l)) := (step_cont hl0).tendsto.comp hT
  have h2 : Tendsto (fun n => step (y n)) atTop (𝓝 l) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hT
    simpa [hyrec] using this
  have hfix : step l = l := tendsto_nhds_unique h1 h2
  refine ⟨l, by linarith, ?_, ?_⟩
  · unfold step at hfix
    have hlog : 0 ≤ Real.log l := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog, div_eq_iff (by linarith)] at hfix
    nlinarith
  · exact (tendsto_add_atTop_iff_nat (N + 1)).mp hT
