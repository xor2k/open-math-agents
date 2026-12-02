import OMAReductions.R_Erdos890_erdos_890_parts_a_R2
import Mathlib

/-!
# Erdős 890 (a), bridge: a window sum that is at most `k` infinitely often
(cast from `ℕ` to `EReal`) bounds the `liminf` by `k`.
-/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R2.H1 := by
  intro h k hk
  have hf : ∃ᶠ n in atTop, (∑ i ∈ range k, (Erdos890.omegaGt k (n + i) : EReal)) ≤ (k : EReal) := by
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨n, hn, hle⟩ := h k hk N₀
    refine ⟨n, hn, ?_⟩
    have : ((∑ i ∈ range k, Erdos890.omegaGt k (n + i) : ℕ) : EReal) ≤ ((k : ℕ) : EReal) := by
      exact_mod_cast hle
    simpa using this
  exact Filter.liminf_le_of_frequently_le' hf
