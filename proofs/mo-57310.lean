import OMAStatements.S_mo_57310
import Mathlib

open OMA.S_mo_57310

private lemma a_apply (p : ℤ × ℤ) : a p = (-p.1, -p.2) := rfl

private lemma b_apply (p : ℤ × ℤ) : b p = (1 - p.2, p.1) := rfl

private lemma ab2_apply (p : ℤ × ℤ) : (a * b ^ 2) p = (p.1 - 1, p.2 - 1) := by
  simp only [Equiv.Perm.mul_apply, sq, a_apply, b_apply]
  ext <;> simp

private lemma perm_pow_four (f : Equiv.Perm (ℤ × ℤ)) : f ^ 4 = f * (f * (f * f)) := by
  simp only [show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    show (2 : ℕ) = 1 + 1 from rfl, pow_succ, pow_zero, one_mul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 ⟨x, y⟩
    simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, a_apply]
    simp
  · ext1 ⟨x, y⟩
    rw [perm_pow_four b]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, b_apply]
    simp
  · ext1 ⟨x, y⟩
    rw [perm_pow_four (a * b)]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, a_apply, b_apply]
    ext <;> simp
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, ab2_apply]
      ext <;> push_cast <;> ring
