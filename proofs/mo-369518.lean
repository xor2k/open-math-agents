import OMAStatements.S_mo_369518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369518.main := by
  intro ι M _ _ p deg ord f g hmul hg h
  have hone : ∀ i, ord i 1 = 0 := by
    intro i
    have h1 := hmul i 1 1
    rw [mul_one] at h1
    linarith
  have hpow : ∀ i (x : M) (n : ℕ), ord i (x ^ n) = (n : ℤ) * ord i x := by
    intro i x n
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      rw [pow_succ, hmul, ih]
      push_cast
      ring
  have hgf : h g = (p : ℤ) * h f := by
    show ∑ i, deg i * ord i (g i) = (p : ℤ) * ∑ i, deg i * ord i (f i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg, hpow]
    ring
  rw [hgf]
  ring
