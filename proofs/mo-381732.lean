import OMAStatements.S_mo_381732
import Mathlib

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let x : Fin n → ℝ := fun i => if i = i0 then 1 else 0
    let y : Fin n → ℝ := fun i => if i = i1 then 1 else 0
    refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp [x]
      split_ifs <;> norm_num
    · intro i
      dsimp [y]
      split_ifs <;> norm_num
    · simp [dot, x]
    · simp [dot, y]
    · simp [dot, x, y, hi.symm]
