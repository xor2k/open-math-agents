import OMAStatements.S_mo_392894

/-!
Source: https://mathoverflow.net/questions/392894
Credit: @Kay0k1

Discrete coarse geometry comparison of finite-propagation kernel operators
on N under the linear metric d1(i, j) = |i - j| and the quadratic metric
d2(i, j) = |i^2 - j^2|. Proves the right shift operator has finite propagation
for d1 but not for d2, separating the two metrics coarsely.
-/

open OMA.S_mo_392894

theorem OMA.solution : type_of% @OMA.S_mo_392894.main := by
  constructor
  · refine ⟨1, ?_⟩
    intro i j hij
    unfold shiftOp
    split_ifs with h
    · exfalso
      subst h
      unfold d1 at hij
      omega
    · rfl
  · rintro ⟨R, hR⟩
    have hzero := hR R (R + 1) (by
      unfold d2
      have hsq : ((R : ℤ) ^ 2 - ((R + 1 : ℕ) : ℤ) ^ 2) = -(2 * (R : ℤ) + 1) := by
        push_cast
        ring
      rw [hsq]
      omega)
    unfold shiftOp at hzero
    simp at hzero
