import OMAStatements.S_mo_227873

open OMA.S_mo_227873 (toleranceRank)
open scoped Matrix.Norms.Frobenius

private theorem exists_minimizing_matrix {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ C : Matrix (Fin m) (Fin n) 𝕜, dist A C ≤ ε ∧ C.rank = toleranceRank A ε hε := by
  classical
  unfold toleranceRank
  exact Nat.find_spec (p := fun k => ∃ C, dist A C ≤ ε ∧ C.rank = k) _

private theorem toleranceRank_le_rank {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    {A C : Matrix (Fin m) (Fin n) 𝕜} {ε : ℝ} (hε : 0 ≤ ε) (hAC : dist A C ≤ ε) :
    toleranceRank A ε hε ≤ C.rank := by
  classical
  unfold toleranceRank
  exact Nat.find_min' _ ⟨C, hAC, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_227873.main := by
  intro 𝕜 _ m n A B ε δ hε hδ hAB
  have transfer (X Y : Matrix (Fin m) (Fin n) 𝕜) (hXY : dist X Y ≤ δ) :
      toleranceRank X (ε + δ) (add_nonneg hε hδ) ≤ toleranceRank Y ε hε := by
    obtain ⟨C, hYC, hC⟩ := exists_minimizing_matrix Y ε hε
    rw [← hC]
    apply toleranceRank_le_rank
    calc
      dist X C ≤ dist X Y + dist Y C := dist_triangle X Y C
      _ ≤ δ + ε := add_le_add hXY hYC
      _ = ε + δ := add_comm δ ε
  refine ⟨?_, transfer A B hAB, transfer B A (by simpa only [dist_comm B A] using hAB)⟩
  obtain ⟨C, hAC, hC⟩ := exists_minimizing_matrix A 0 le_rfl
  exact hC.symm.trans (congrArg Matrix.rank (dist_le_zero.mp hAC).symm)
