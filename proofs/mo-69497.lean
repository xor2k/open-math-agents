import OMAStatements.S_mo_69497

/-! The action through the augmentation makes `1` a cyclic generator of `k`.
The integral relation is precisely what makes `x ↦ x • b` linear over `A`. -/
theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε I
  let moduleA : Module A k := Module.compHom k ε.toRingHom
  have eval_eq (f : k →ₗ[A] A) (x : k) : f x = x • f 1 := by
    have h := f.map_smul (algebraMap k A x) (1 : k)
    change f (ε (algebraMap k A x) * 1) = algebraMap k A x * f 1 at h
    simpa only [ε.commutes, Algebra.algebraMap_self_apply, mul_one, ← Algebra.smul_def] using h
  let eval (f : k →ₗ[A] A) : I := ⟨f 1, by
    change ∀ a : A, a * f 1 = ε a • f 1
    intro a
    have h := f.map_smul a (1 : k)
    change f (ε a * 1) = a * f 1 at h
    rw [mul_one, eval_eq] at h
    exact h.symm⟩
  let lift (b : I) : k →ₗ[A] A :=
    { toFun := fun x => x • (b : A)
      map_add' := fun x y => add_smul x y (b : A)
      map_smul' := by
        intro a x
        change (ε a * x) • (b : A) = a * (x • (b : A))
        have hb : ∀ a : A, a * (b : A) = ε a • (b : A) := b.property
        rw [Algebra.mul_smul_comm, hb a, smul_smul, mul_comm x (ε a)] }
  let E : (k →ₗ[A] A) ≃ₗ[k] I :=
    { toFun := eval
      invFun := lift
      left_inv := by
        intro f
        ext x
        exact (eval_eq f x).symm
      right_inv := by
        intro b
        apply Subtype.ext
        exact one_smul k (b : A)
      map_add' := by
        intro f g
        rfl
      map_smul' := by
        intro c f
        rfl }
  exact ⟨E, fun _ => rfl⟩
