import OMAReductions.R_erdos_371_R3
import Mathlib

/-! If `(k+1)·|2 c(N) - N| < 2N` holds eventually for every `k`, then
`|c(N)/N - 1/2| = |2 c(N) - N| / (2N) < 1/(k+1)` eventually, so `c(N)/N → 1/2`. -/

namespace Erdos371Bridge

lemma bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ((k : ℤ) + 1) * |2 * ((f N : ℕ) : ℤ) - 1 * N| < 2 * N) :
    Filter.Tendsto (fun N : ℕ => ((f N : ℕ) : ℝ) / N) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hI := hN₀ N (le_of_max_le_left hN)
  have hR : ((k : ℝ) + 1) * |2 * (f N : ℝ) - N| < 2 * N := by
    have := (Int.cast_lt (R := ℝ)).mpr hI
    push_cast at this
    simpa using this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have e : (f N : ℝ) / N - 1 / 2 = (2 * (f N : ℝ) - N) / (2 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * N)]
  calc |2 * (f N : ℝ) - N| / (2 * N) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hk1]
        linarith
    _ < ε := hk

end Erdos371Bridge

theorem OMA.solution : OMA.R_erdos_371_R3.H1 := by
  unfold OMA.R_erdos_371_R3.H1
  intro h
  exact Erdos371Bridge.bridge _ h
