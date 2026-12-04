import OMAStatements.S_arxiv_2512_02570
import Mathlib

open OMA.S_arxiv_2512_02570

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570.main := by
  intro m₁ m₂ n₁ n₂ h
  let u : ℤ := (m₁ + m₂) / 2 - (n₁ + n₂) / 2
  have hu : 2 * u = m₁ + m₂ - (n₁ + n₂) := by
    dsimp [u]
    omega
  refine ⟨u, m₁ - n₁ + u, Prod.ext ?_ ?_⟩ <;>
    simp [Prod.add_def, Prod.smul_def] <;> omega
