import OMAStatements.S_mo_333515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  have key : ∀ y : R, Irreducible (φ y) ↔ Irreducible y := fun y =>
    MulEquiv.irreducible_iff φ.toMulEquiv
  have : ∀ n : ℕ, Irreducible ((φ : R → R)^[n] x) ↔ Irreducible x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', key, ih]
  simp [this]
