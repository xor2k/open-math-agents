import OMAStatements.S_mo_362442

theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hl hr φ
  have hφ (x : A) : MulOpposite.op x • φ 1 = φ x := by
    rw [← φ.map_smul, op_smul_eq_mul, one_mul]
  let w := ψ (φ 1)
  have ht (x : A) : ψ (φ x) = w * x := by
    rw [← hφ x, hr]
  have hinj : Function.Injective (fun x : A => w * x) := by
    intro x y h
    apply φ.injective
    apply ψ.injective
    rw [ht, ht]
    exact h
  let v := φ.symm (ψ.symm 1)
  have hw : w * v = 1 := by
    rw [← ht]
    simp [v]
  have hv : v * w = 1 := by
    apply hinj
    change w * (v * w) = w * 1
    rw [← mul_assoc, hw, one_mul, mul_one]
  let u : Aˣ := ⟨w, v, hw, hv⟩
  let e : A ≃ₐ[R] A :=
    { toFun := fun x => v * x * w
      invFun := fun x => w * x * v
      left_inv := by
        intro x
        simp only [← mul_assoc, hw, one_mul]
        rw [mul_assoc, hw, mul_one]
      right_inv := by
        intro x
        simp only [← mul_assoc, hv, one_mul]
        rw [mul_assoc, hv, mul_one]
      map_add' := by intro x y; rw [mul_add, add_mul]
      map_mul' := by
        intro x y
        simp only [← mul_assoc]
        rw [mul_assoc (v * x) w v, hw, mul_one]
      commutes' := by
        intro r
        rw [← Algebra.commutes r v, mul_assoc, hv, mul_one] }
  let f := g.trans e
  have hf (a : A) : w * f a = g a * w := by
    change w * (v * g a * w) = _
    rw [← mul_assoc, ← mul_assoc, hw, one_mul]
  refine ⟨f, ?_, ⟨u, fun a => rfl⟩, ?_, ?_⟩
  · intro a
    apply φ.injective
    rw [φ.apply_symm_apply]
    apply ψ.injective
    rw [ht, hf, hl]
  · intro a x c
    apply ψ.injective
    rw [ht, hl, hr, ht, ← mul_assoc, ← mul_assoc, hf]
    simp only [mul_assoc]
  · intro y
    exact ⟨φ.symm y, (hφ _).trans (φ.apply_symm_apply y)⟩
