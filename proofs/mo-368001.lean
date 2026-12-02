import OMAStatements.S_mo_368001
import Mathlib

namespace OMA.S_mo_368001

theorem solution_aux :
    ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin n)))
      (ρ : FreeGroup (Fin n) →* (ℝ ≃o ℝ)), ρ ≠ 1 →
    ((∃ σ : (FreeGroup (Fin n) ⋊[cyclicAction φ] Multiplicative ℤ) →* (ℝ ≃o ℝ),
        σ.comp SemidirectProduct.inl = ρ) ↔
      ∃ h : ℝ ≃o ℝ, ∀ i : Fin n,
        h * ρ (FreeGroup.of i) * h⁻¹ = ρ (φ (FreeGroup.of i))) := by
  intro n φ ρ _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ (SemidirectProduct.inr (Multiplicative.ofAdd 1)), fun i => ?_⟩
    have e : φ (FreeGroup.of i) = cyclicAction φ (Multiplicative.ofAdd 1) (FreeGroup.of i) := by
      simp [cyclicAction]
    rw [← hσ, e]
    simp only [MonoidHom.comp_apply, SemidirectProduct.inl_aut, map_mul, map_inv]
  · rintro ⟨h, hh⟩
    have key : ∀ g, h * ρ g * h⁻¹ = ρ (φ g) := by
      intro g
      induction g using FreeGroup.induction_on with
      | C1 => simp
      | of i => exact hh i
      | inv_of i ih => simp only [map_inv]; rw [← hh i]; group
      | mul x y hx hy => simp only [map_mul, ← hx, ← hy]; group
    refine ⟨SemidirectProduct.lift ρ (zpowersHom _ h) ?_, ?_⟩
    · intro k
      refine MonoidHom.ext fun g => ?_
      simp only [cyclicAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersHom_apply, MulAut.conj_apply]
      induction k using Multiplicative.rec with
      | ofAdd k =>
        show ρ ((φ ^ k) g) = (h ^ k) * ρ g * (h ^ k)⁻¹
        induction k using Int.induction_on generalizing g with
        | zero => simp
        | succ m ih =>
          rw [zpow_add_one, zpow_add_one, MulAut.mul_apply, ih, ← key]; group
        | pred m ih =>
          rw [zpow_sub_one, zpow_sub_one, MulAut.mul_apply, ih]
          have := key ((φ⁻¹) g)
          simp only [MulAut.apply_inv_self] at this
          have h2 : ρ (φ⁻¹ g) = h⁻¹ * ρ g * h := by rw [← this]; group
          rw [h2]; group
    · ext; simp

end OMA.S_mo_368001

theorem OMA.solution : type_of% @OMA.S_mo_368001.main := OMA.S_mo_368001.solution_aux
