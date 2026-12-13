import OMAStatements.S_mo_306813

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  have cancel (u : unitary A) (x : A) : star (u : A) * (u * x) = x := by
    rw [← mul_assoc, u.property.1, one_mul]
  have cancel' (u : unitary A) (x : A) : (u : A) * (star (u : A) * x) = x := by
    rw [← mul_assoc, u.property.2, one_mul]
  let Ad : unitary A → (A ≃⋆ₐ[R] A) := fun u =>
    { toFun := fun x => (u : A) * x * star (u : A)
      invFun := fun x => star (u : A) * x * (u : A)
      left_inv := by
        intro x
        simp only [mul_assoc, u.property.1, mul_one, cancel]
      right_inv := by
        intro x
        simp only [mul_assoc, u.property.2, mul_one, cancel']
      map_mul' := by
        intro x y
        simp only [mul_assoc, cancel]
      map_add' := by
        intro x y
        simp only [mul_add, add_mul]
      map_smul' := by
        intro r x
        simp only [mul_smul_comm, smul_mul_assoc]
      map_star' := by
        intro x
        simp only [star_mul, star_star, mul_assoc] }
  refine ⟨Ad, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply StarAlgEquiv.ext
    intro x
    change (1 : A) * x * star (1 : A) = x
    simp
  · intro u v x
    change ((u : A) * (v : A)) * x * star ((u : A) * (v : A)) =
      (u : A) * ((v : A) * x * star (v : A)) * star (u : A)
    simp only [star_mul, mul_assoc]
  · intro u
    apply StarAlgEquiv.ext
    intro x
    change star (u : A) * x * (u : A) = star (u : A) * x * star (star (u : A))
    rw [star_star]
  · intro u
    rw [Subalgebra.mem_center_iff]
    constructor
    · intro h x
      have hx : (u : A) * x * star (u : A) = x := DFunLike.congr_fun h x
      calc
        x * (u : A) = ((u : A) * x * star (u : A)) * (u : A) := congrArg (· * (u : A)) hx.symm
        _ = (u : A) * x := by rw [mul_assoc, u.property.1, mul_one]
    · intro h
      apply StarAlgEquiv.ext
      intro x
      change (u : A) * x * star (u : A) = x
      rw [← h x, mul_assoc, u.property.2, mul_one]
