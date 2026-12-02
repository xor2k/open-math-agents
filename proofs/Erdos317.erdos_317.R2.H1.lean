import OMAReductions.R_Erdos317_erdos_317_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos317_erdos_317_R2.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun n hn => ?_⟩
  obtain ⟨δ, h1, h2, h3⟩ := h n hn
  refine ⟨δ, h1, ?_⟩
  have e : |∑ k, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| = ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) := by
    push_cast
    rfl
  have h2' : (0 : ℝ) < ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) := by exact_mod_cast h2
  have h3' : (2 : ℝ) ^ n * ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) < C := by exact_mod_cast h3
  show 0 < |∑ k, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| ∧ _
  rw [e]
  refine ⟨h2', ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  nlinarith
