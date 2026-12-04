import OMAStatements.S_mo_370483

open OMA.S_mo_370483

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let A := RingCat.of (Matrix (Fin 2) (Fin 2) ℤ)
  let f : ℤ × ℤ →+* A :=
    (Matrix.diagonalRingHom (Fin 2) ℤ).comp
      { toFun := fun z i => if i = 0 then z.1 else z.2
        map_one' := by funext i; split <;> rfl
        map_zero' := by funext i; split <;> rfl
        map_mul' := by intro x y; funext i; by_cases h : i = 0 <;> simp [h]
        map_add' := by intro x y; funext i; by_cases h : i = 0 <;> simp [h] }
  refine ⟨A, f, ?_⟩
  rintro ⟨B, C, e, he⟩
  let x : A := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  have hc : f (1, 0) * x = x * f (1, 0) := by
    apply e.injective
    simp [he, Prod.mul_def]
  have h := congrArg (fun m : A => m 0 1) hc
  change ((Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℤ) else 0) * x) 0 1 =
    (x * (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℤ) else 0)) 0 1 at h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  norm_num [Fin.sum_univ_two, Matrix.diagonal, x] at h
