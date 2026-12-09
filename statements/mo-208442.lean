import Mathlib

theorem main (k : Type*) [Field k] [CharZero k] (n d : ℕ) (hd : 1 ≤ d)
    (f : MvPolynomial (Fin n) k) (hf : f.IsHomogeneous d) :
    (∃ u v : MvPolynomial (Fin n) k, ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      u.IsHomogeneous a ∧ v.IsHomogeneous b ∧ f = u * v) ↔ ¬ Irreducible f := by
  sorry