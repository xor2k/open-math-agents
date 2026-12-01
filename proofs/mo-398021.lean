import OMAStatements.S_mo_398021

open MvPolynomial

/-- A nowhere-zero evaluation has positive square, and a positive product has
nowhere-zero factors. -/
theorem OMA.solution : type_of% @OMA.S_mo_398021.main := by
  intro n m g p S _
  constructor
  · intro hp
    refine ⟨p, ?_⟩
    intro x hx
    rw [eval_mul]
    exact mul_self_pos.mpr (hp x hx)
  · rintro ⟨q, hq⟩ x hx hzero
    have hpos := hq x hx
    rw [eval_mul, hzero, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
