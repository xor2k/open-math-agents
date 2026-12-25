import OMAStatements.S_mo_69276
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_69276 Filter Topology

lemma u_tendsto (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t : ℝ => (t ^ m) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => (t ^ m) ^ 2) := by fun_prop
  have h2 := h.tendsto 0
  simp only [zero_pow hm.ne', zero_pow two_ne_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma metric_zero (m k : ℕ) (b : ℝ → ℝ) : metric m k b 0 = b 0 := by
  simp [metric, raw, small]

lemma metric_one (m : ℕ) (b : ℝ → ℝ) : metric m 1 b = b := by
  funext t
  by_cases ht : t = 0
  · subst ht
    exact metric_zero m 1 b
  · have : (t ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
    simp only [metric, raw, small, if_neg ht, pow_one]
    rw [inv_mul_cancel₀ this, one_mul]

lemma key (m : ℕ) (hm : 0 < m) (b : ℝ → ℝ) (hb : Continuous b) (hpos : 0 < b 0) (k : ℕ)
    (h : ContinuousAt (metric m k b) 0) : k = 1 := by
  have h1 : Tendsto (metric m k b) (𝓝[≠] 0) (𝓝 (b 0)) := by
    have := h.tendsto
    rw [metric_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hb1 : Tendsto b (𝓝[≠] 0) (𝓝 (b 0)) := (hb.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu := u_tendsto m hm
  rcases k with _ | _ | j
  · exfalso
    have h2 := h1.mul hu
    have h3 : Tendsto b (𝓝[≠] 0) (𝓝 (b 0 * 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      have : (t ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht')
      simp only [metric, raw, small, if_neg ht']
      rw [pow_zero, mul_one, mul_right_comm, inv_mul_cancel₀ this, one_mul]
    have := tendsto_nhds_unique hb1 h3
    linarith
  · rfl
  · exfalso
    have h2 := (hu.pow (j + 1)).mul hb1
    have h3 : Tendsto (metric m (j + 1 + 1) b) (𝓝[≠] 0) (𝓝 (0 ^ (j + 1) * b 0)) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      have : (t ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht')
      simp only [metric, raw, small, if_neg ht']
      rw [pow_succ' _ (j + 1), inv_mul_cancel_left₀ this]
    have := tendsto_nhds_unique h1 h3
    rw [zero_pow (Nat.succ_ne_zero j), zero_mul] at this
    linarith

lemma raw_eq (m : ℕ) : metric m 0 (fun _ => 1) = raw m := by
  funext t
  simp [metric]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_69276.main := by
  intro m hm
  refine ⟨fun h => ?_, fun b hb hpos => ?_⟩
  · rw [← OMA_Helpers.raw_eq] at h
    exact absurd (OMA_Helpers.key m hm _ continuous_const one_pos 0 h) (by decide)
  · refine ⟨OMA_Helpers.metric_one m b, ?_, fun k => ⟨?_, ?_⟩⟩
    · rw [OMA_Helpers.metric_one]
      exact hb
    · exact OMA_Helpers.key m hm b hb.continuous (hpos 0) k
    · rintro rfl
      rw [OMA_Helpers.metric_one]
      exact hb.continuous.continuousAt
