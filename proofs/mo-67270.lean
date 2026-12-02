import OMAStatements.S_mo_67270
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  -- Shift the block index by one or two according to the coordinate within the block.
  let step : Fin 2 → Fin 4 := fun r => if r = 0 then 1 else 2
  let σ : Equiv.Perm (Fin 4 × Fin 2) :=
    { toFun := fun (i, r) => (i + step r, r)
      invFun := fun (j, s) => (j - step s, s)
      left_inv := fun (i, r) => by simp
      right_inv := fun (j, s) => by simp }
  have entry (i j : Fin 4) (r s : Fin 2) :
      σ.permMatrix ℚ (i, r) (j, s) = if i + step r = j ∧ r = s then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, σ, Prod.mk.injEq]
  refine ⟨σ.permMatrix ℚ, (σ⁻¹).permMatrix ℚ, ?_, ?_, ?_⟩
  · intro i r s
    have hstep : step r ≠ 0 := by
      dsimp [step]
      split <;> decide
    have h : i + step r ≠ i := fun he =>
      hstep (add_left_cancel (show i + step r = i + 0 by simpa using he))
    simp only [entry, h, false_and, if_false]
  · intro i j
    change (Matrix.of fun r s : Fin 2 => σ.permMatrix ℚ (i, r) (j, s)).det = 0
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, entry]
    have hshift : i + 1 ≠ i + 2 := fun h =>
      (by decide : (1 : Fin 4) ≠ 2) (add_left_cancel h)
    by_cases h : i + 1 = j
    · have h' : i + 2 ≠ j := h ▸ hshift.symm
      simp [step, h, h']
    · simp [step, h]
  · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
