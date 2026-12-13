import OMAStatements.S_mo_81417
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.one_fin_two, hn]
  · simp [Matrix.one_fin_two, hn]
  · intro a b c d
    intro hg
    refine ⟨?_, ?_, ⟨c, rfl⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · rw [Matrix.det_fin_two_of] at hg ⊢
      refine Eq.trans ?_ hg
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
