import OMAStatements.S_mo_439692

open Polynomial OMA.S_mo_439692

theorem OMA.solution : type_of% @OMA.S_mo_439692.main := by
  let atZero : P →ₗ[ℚ] ℚ := leval 0
  let e : CochainEdge :=
    { left := atZero
      right := atZero + atZero.comp derivative
      edge := atZero
      commutes := by
        intro p
        change atZero (derivative p) = atZero p + atZero (derivative p) - atZero p
        abel }
  refine ⟨0, e, fun _ => rfl, ?_⟩
  rintro ⟨q, -, h⟩
  have hX : q.eval 1 = 1 := by
    have hx := h (X : P)
    change (X : P).eval 0 + (derivative (X : P)).eval 0 = (X : P).eval (q.eval 1) at hx
    simpa using hx.symm
  have hXX := h ((X : P) * X)
  change ((X : P) * X).eval 0 + (derivative ((X : P) * X)).eval 0 =
    ((X : P) * X).eval (q.eval 1) at hXX
  simp [derivative_mul, eval_mul, hX] at hXX
