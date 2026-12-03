import OMAStatements.S_mo_449793
import Mathlib

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  have hsum : ∀ (g : Bool → Bool → ℚ),
      (∑ f : Fin 2 → Bool, g (f 0) (f 1)) =
      g false false + g false true + g true false + g true true := by
    intro g
    rw [← Equiv.sum_comp fin2BoolEquiv.symm]
    simp [fin2BoolEquiv, Fintype.sum_prod_type]
    ring
  constructor
  · rw [hsum (fun a b => (((if a then (1 : ℚ) else -1) + (if b then 1 else -1)) / 2) ^ 2)]
    norm_num
  · rw [hsum (fun a b => (((if a then (1 : ℚ) else -1) - (if b then 1 else -1)) / 2) ^ 2)]
    norm_num
