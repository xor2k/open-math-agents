import OMAStatements.S_mo_497826
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  let μ : V → (V →ₗ[ℝ] G) := fun Φ => LinearMap.adjoint (ρ.flip Φ)
  have h (Φ : V) (ξ : G) (w : V) : ⟪ξ, μ Φ w⟫ = ⟪ρ ξ Φ, w⟫ :=
    LinearMap.adjoint_inner_right (ρ.flip Φ) ξ w
  refine ⟨μ, h, ?_, ?_, ?_, ?_⟩
  · intro Φ m hm
    apply LinearMap.ext
    intro w
    exact ext_inner_left ℝ fun ξ => (hm ξ w).trans (h Φ ξ w).symm
  · intro Φ w α
    have d : HasDerivAt (fun t : ℝ => w + t • ρ α Φ) (ρ α Φ) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (ρ α Φ)).const_add w)
    rw [h, real_inner_comm]
    simpa [← mul_assoc, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using d.norm_sq.const_mul (1 / 2 : ℝ)
  · intro U W intertwine Φ w
    apply ext_inner_left ℝ
    intro x
    obtain ⟨ξ, rfl⟩ := U.surjective x
    rw [h, intertwine, W.inner_map_map, U.inner_map_map, h]
  · intro skew Φ
    apply ext_inner_left ℝ
    intro ξ
    rw [h, inner_zero_right]
    have e := skew ξ Φ Φ
    rw [real_inner_comm (ρ ξ Φ)] at e
    linarith
