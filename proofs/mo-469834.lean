import OMAStatements.S_mo_469834

open OMA.S_mo_469834

theorem OMA.solution : type_of% @OMA.S_mo_469834.main := by
  let s : H Unit →ₗ[ℤ] H (Unit × Bool) :=
    { toFun := fun x p => if p.2 = false then x p.1 else 0
      map_add' := by
        intro x y
        funext p
        by_cases h : p.2 = false <;> simp [h]
      map_smul' := by
        intro c x
        funext p
        by_cases h : p.2 = false <;> simp [h] }
  refine ⟨Unit, Bool, inferInstance, inferInstance, false, s, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rfl
  · have vanishes (z : TensorProduct ℤ (H Unit) (H Bool)) :
        leray s z ((), true) = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
          change (0 : ℤ) * y true = 0
          exact zero_mul _
      | add x y hx hy =>
          simp only [map_add, Pi.add_apply, hx, hy, add_zero]
    intro h
    obtain ⟨z, hz⟩ := h.surjective (fun _ => 1)
    exact zero_ne_one ((vanishes z).symm.trans (congrFun hz ((), true)))
