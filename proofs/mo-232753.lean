import OMAStatements.S_mo_232753

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  have compat (k : K) (n : N) (a : A) :
      β k (α n a) = α (γ k n) (β k a) := by
    simpa only [SemidirectProduct.mul_def, hθ, map_one, one_mul] using
      congrArg SemidirectProduct.left
        (map_mul (θ k) (⟨1, n⟩ : A ⋊[α] N) ⟨a, 1⟩)
  let δ : (N ⋊[γ] K) →* MulAut A :=
    { toFun := fun x => α x.left * β x.right
      map_one' := by
        change α 1 * β 1 = 1
        simp
      map_mul' := by
        intro x y
        apply MulEquiv.ext
        intro a
        change (α (x.left * γ x.right y.left) * β (x.right * y.right)) a =
          ((α x.left * β x.right) * (α y.left * β y.right)) a
        simp only [map_mul, MulAut.mul_apply, compat] }
  let e : ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[δ] (N ⋊[γ] K)) :=
    { toFun := fun x => ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
      invFun := fun x => ⟨⟨x.left, x.right.left⟩, x.right.right⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := by
        rintro ⟨⟨a, n⟩, k⟩ ⟨⟨b, m⟩, l⟩
        simp only [SemidirectProduct.mul_def, hθ]
        rfl }
  exact ⟨δ, e, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
