import OMAStatements.S_mo_473435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    refine ⟨n, le_refl n, fun y hy => ⟨y, hy, hy, le_refl y⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨z, hz, h1, h2⟩ := h (x + 1) (Set.mem_iUnion.2 ⟨x + 1, Set.mem_Iic.2 (le_refl _)⟩)
    omega
