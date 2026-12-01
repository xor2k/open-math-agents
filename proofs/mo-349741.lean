import OMAStatements.S_mo_349741

open MvPolynomial

/-- Gustavo Granja's Steenrod-square obstruction reduces to the fact that
`c₃` survives after setting `c₂ = 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_349741.main := by
  intro n hn a b x y z S T hS hT
  rintro ⟨f, hf, hcomm⟩
  have heq : f a * y = x * y + z := by
    calc
      f a * y = f (a * b) := by rw [map_mul, hf]
      _ = T y := by rw [← hS, hcomm, hf]
      _ = x * y + z := hT
  let value : Fin n → ZMod 2 := fun i => if i.val = 2 then 1 else 0
  have hy : eval value y = 0 := by
    change eval value (X (⟨1, by omega⟩ : Fin n)) = 0
    rw [eval_X]
    rfl
  have hz : eval value z = 1 := by
    change eval value (X (⟨2, by omega⟩ : Fin n)) = 1
    rw [eval_X]
    rfl
  have hzero : (0 : ZMod 2) = 1 := by
    simpa only [map_mul, map_add, hy, hz, mul_zero, zero_add] using
      congrArg (eval value) heq
  exact zero_ne_one hzero
