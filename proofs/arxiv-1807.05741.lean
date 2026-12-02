import OMAStatements.S_arxiv_1807_05741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  have key : ∀ n : ℕ, Real.sqrt n ^ 2 = (n:ℝ) := fun n => Real.sq_sqrt (Nat.cast_nonneg n)
  refine ⟨fun n β => ?_, fun n κ₃ κ₄ => ?_⟩
  · simp only [OMA.S_arxiv_1807_05741.expect₁, OMA.S_arxiv_1807_05741.mass₁, OMA.S_arxiv_1807_05741.vals₁, Fin.sum_univ_four]
    simp
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · have k := key n
    simp only [OMA.S_arxiv_1807_05741.expect₂, OMA.S_arxiv_1807_05741.mass₂, OMA.S_arxiv_1807_05741.vals₂, Fin.sum_univ_five,
      OMA.S_arxiv_1807_05741.cumulant₃, OMA.S_arxiv_1807_05741.cumulant₄]
    simp
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro h
    have h1 := h 1
    have h3 := h 3
    simp at h1 h3
    linarith
