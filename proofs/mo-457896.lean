import OMAStatements.S_mo_457896

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  have h₁ : star (u : A) * (u : A) = 1 := u.property.1
  have h₂ : (u : A) * star (u : A) = 1 := u.property.2
  have cancel₁ (x : A) : star (u : A) * ((u : A) * x) = x := by
    rw [← mul_assoc, h₁, one_mul]
  have cancel₂ (x : A) : (u : A) * (star (u : A) * x) = x := by
    rw [← mul_assoc, h₂, one_mul]
  refine ⟨{
    toFun := fun x => (u : A) * x * star (u : A)
    invFun := fun x => star (u : A) * x * (u : A)
    left_inv := by
      intro x
      simp only [mul_assoc, cancel₁, h₁, mul_one]
    right_inv := by
      intro x
      simp only [mul_assoc, cancel₂, h₂, mul_one]
    map_mul' := by
      intro x y
      simp only [mul_assoc, cancel₁]
    map_add' := by
      intro x y
      simp only [mul_add, add_mul]
    map_star' := by
      intro x
      simp only [star_mul, star_star, mul_assoc]
  }, fun _ => rfl, fun _ => rfl⟩
