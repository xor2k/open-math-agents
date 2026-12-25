import OMAStatements.S_mo_500173

/-!
Source: https://mathoverflow.net/questions/500173
Credit: @Kay0k1

Component-level Picard calculation. In the monoid of module isomorphism classes, one-sided inverses on opposite sides determine a unique inverse and invertibles are closed under products. A unital interchange operation on units forces commutativity. No spectral braiding asserted.
-/

open OMA.S_mo_500173

theorem OMA.solution : type_of% @OMA.S_mo_500173.main := by
  intro M _
  refine ⟨?_,?_,?_⟩
  · intro a b c l r
    have e : b = c := by calc
      b = b*(a*c) := by rw [r,mul_one]
      _ = c := by rw [← mul_assoc,l,one_mul]
    exact ⟨e, by rw [e,r]⟩
  · intro a b c d ab ba cd dc
    constructor
    · rw [← mul_assoc, mul_assoc a c d, cd, mul_one, ab]
    · rw [← mul_assoc, mul_assoc d b a, ba, mul_one, dc]
  · intro t r l m a b
    have h := m a 1 1 b
    have k := m 1 a b 1
    simp only [one_mul,mul_one,r,l] at h k
    exact h.symm.trans k
