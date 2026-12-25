import OMAStatements.S_mo_484523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e₁ e₂ e₃ x y hx1 hx2 hx3
    dsimp only
    intro hy
    let sq : Kˣ →* Kˣ :=
      { toFun := fun u ↦ u ^ 2, map_one' := one_pow 2, map_mul' := fun a b ↦ mul_pow a b 2 }
    constructor
    · have hy0 : y ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy
        exact mul_ne_zero (mul_ne_zero hx1 hx2) hx3 hy.symm
      rw [QuotientGroup.eq_one_iff]
      refine ⟨Units.mk0 y hy0, ?_⟩
      apply Units.ext
      simpa [sq] using hy
    · intro q
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      change (QuotientGroup.mk (u ^ 2) : Kˣ ⧸ sq.range) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
  · intro G _
    dsimp only
    let μ : G × G × G →* G :=
      { toFun := fun p ↦ p.1 * p.2.1 * p.2.2
        map_one' := by simp
        map_mul' := fun p q ↦ by dsimp only [Prod.fst_mul, Prod.snd_mul]; ac_rfl }
    let e : μ.ker ≃* G × G :=
      { toFun := fun p ↦ (p.1.1, p.1.2.1)
        invFun := fun ⟨a, b⟩ ↦ ⟨(a, b, (a * b)⁻¹), by change a * b * (a * b)⁻¹ = 1; group⟩
        left_inv := fun ⟨⟨a, b, c⟩, h⟩ ↦ by
          apply Subtype.ext
          change a * b * c = 1 at h
          have hc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right h
          subst hc; rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨e⟩
  · intro K _ e₁ e₂ e₃ h12 h13 h23
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
      (sub_ne_zero.mpr h23))
