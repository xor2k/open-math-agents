import OMAStatements.S_mo_474584
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, g, m, ⟨e⟩⟩
  have h := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
    Module.finrank_prod, Module.finrank_self] at h
  generalize Module.finrank ℚ V = n at h
  cases n with
  | zero => simp at h
  | succ n =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hn : 2 ≤ n.succ.succ := by omega
      have hb := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
      rw [h] at hb
      exact (by decide : ¬ (2 * 2 * 2 ≤ 1 + 1)) hb
