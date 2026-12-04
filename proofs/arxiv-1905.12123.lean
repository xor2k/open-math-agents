import OMAStatements.S_arxiv_1905_12123
import Mathlib

open OMA.S_arxiv_1905_12123
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a _ _ m hm hpair
  rw [ae_all_iff]
  intro x
  have h0 : (∫⁻ ω, jointCount m x x ω ∂μ) = 0 := by
    rw [hpair x x]
    simp [Matrix.det_fin_two]
  have hjc : (fun ω => jointCount m x x ω) =
      (fun n : ℕ => ((n * (n - 1) : ℕ) : ENNReal)) ∘ (fun ω => m ω x) := by
    ext ω
    change ((m ω x * (if x = x then m ω x - 1 else m ω x) : ℕ) : ENNReal) =
      ((m ω x * (m ω x - 1) : ℕ) : ENNReal)
    rw [if_pos rfl]
  have hmeas : Measurable (fun ω => jointCount m x x ω) := by
    rw [hjc]
    exact Measurable.comp
      (measurable_of_countable (fun n : ℕ => ((n * (n - 1) : ℕ) : ENNReal)))
      (hm x)
  have hae : (fun ω => jointCount m x x ω) =ᵐ[μ] 0 := by
    rw [← lintegral_eq_zero_iff]
    all_goals assumption
  refine Filter.Eventually.mono hae ?_
  intro ω hω
  by_contra hle
  obtain ⟨k, hm_val⟩ : ∃ k, m ω x = k + 2 := ⟨m ω x - 2, by omega⟩
  have hk : m ω x * (m ω x - 1) = ((k + 2) * k + k + 1) + 1 := by
    rw [hm_val]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    ring
  change ((m ω x * (if x = x then m ω x - 1 else m ω x) : ℕ) : ENNReal) = 0 at hω
  rw [if_pos rfl, hk] at hω
  simp at hω
