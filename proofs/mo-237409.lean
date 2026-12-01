import OMAStatements.S_mo_237409

open scoped Quandles
open OMA.S_mo_237409 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_237409.main := by
  constructor
  · intro R X _ a
    refine ⟨{
      act := hemiAct a
      invAct := fun x y => ((a x.2).symm y.1, x.2 ◃⁻¹ y.2)
      self_distrib := ?_
      left_inv := ?_
      right_inv := ?_ }, fun _ _ => rfl⟩
    · intro x y z
      have h : a (x.2 ◃ y.2) * a x.2 = a x.2 * a y.2 := by
        rw [ShelfHom.map_act, Quandle.conj_act_eq_conj]
        simp [mul_assoc]
      exact Prod.ext (congrArg (fun p : Equiv.Perm X => p z.1) h.symm) Shelf.self_distrib
    · intro x y
      exact Prod.ext ((a x.2).symm_apply_apply y.1) (Rack.invAct_act_eq x.2 y.2)
    · intro x y
      exact Prod.ext ((a x.2).apply_symm_apply y.1) (Rack.act_invAct_eq x.2 y.2)
  · intro N G _ _ φ
    have h_section (x y : N ⋊[φ] G) :
        inr x.right * y * (inr x.right)⁻¹ = groupHemiAct φ x y := by
      ext <;> simp [groupHemiAct]
    refine ⟨h_section, ?_⟩
    constructor
    · intro h n y
      have h_conj : (inl n : N ⋊[φ] G) * y * (inl n)⁻¹ = y := by
        rw [h, ← h_section]
        simp
      exact mul_inv_eq_iff_eq_mul.mp h_conj
    · intro h x y
      rw [← h_section]
      let k : N ⋊[φ] G := inl x.left
      let g : N ⋊[φ] G := inr x.right
      change x * y * x⁻¹ = g * y * g⁻¹
      have hx : k * g = x := inl_left_mul_inr_right x
      have hk : Commute k (g * y * g⁻¹) := h x.left _
      calc
        x * y * x⁻¹ = k * (g * y * g⁻¹) * k⁻¹ := by
          rw [← hx, mul_inv_rev]
          simp only [mul_assoc]
        _ = g * y * g⁻¹ := by rw [hk.eq, mul_assoc, mul_inv_cancel, mul_one]
