import OMAStatements.S_mo_501111

open OMA.S_mo_501111

theorem OMA.solution : type_of% @OMA.S_mo_501111.main := by
  intro G Y _ _ _ χ
  let e : weight Y χ ≃ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun f y => f.val (1, y)
      invFun := fun h => ⟨fun p => χ p.1 * h p.2, by
        intro g x y
        change χ (g * x) * h y = χ g * (χ x * h y)
        rw [map_mul, mul_assoc]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext ⟨x, y⟩
        have hf : ∀ g z w, f.val (g * z, w) = χ g * f.val (z, w) := f.property
        simpa only [mul_one] using (hf x 1 y).symm
      right_inv := by
        intro h
        funext y
        change χ 1 * h y = h y
        rw [map_one, one_mul]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨⟨e, fun f y => rfl⟩, e.finrank_eq.trans ?_⟩
  exact Module.finrank_fintype_fun_eq_card ℂ
