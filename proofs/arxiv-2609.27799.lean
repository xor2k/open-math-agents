import OMAStatements.S_arxiv_2609_27799
import Mathlib

open OMA.S_arxiv_2609_27799

private theorem combination_coords (a b c d e : ℤ) :
    combination a b c d e = (-b - c + d + e, a + b - c - d, b + 3 * c + d) := by
  simp [combination, q₁, q₂, q₃, q₄, q₅, Prod.smul_mk, Prod.mk_add_mk]
  exact ⟨by ring, by ring, by ring⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y - z, z, 0, 0, x + z, ?_⟩
    rw [combination_coords]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · decide
  · decide
  · intro a b c d e
    rw [combination_coords]
    change (-b - c + d + e, a + b - c - d, b + 3 * c + d) = (0, 0, 0) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hz⟩
      refine ⟨(c, d + c), ?_, ?_⟩
      · exact ⟨by omega, by omega, rfl, by omega, by omega⟩
      · rintro ⟨u, v⟩ ⟨_, _, hc, hd, _⟩
        exact Prod.ext hc.symm (by omega)
    · rintro ⟨⟨u, v⟩, ⟨ha, hb, hc, hd, he⟩, _⟩
      exact ⟨by omega, by omega, by omega⟩
