import OMAStatements.S_mo_315931
import Mathlib

namespace OMA.P_mo_315931

open OMA.S_mo_315931

end OMA.P_mo_315931

open OMA.P_mo_315931 OMA.S_mo_315931 in
theorem OMA.solution : type_of% @OMA.S_mo_315931.main := by
  intro Ω₁ Ω₃ _ _ _ _ S₁ B C ip₁ ip₃ N a b hS hCB hsym1 hsym3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    simp only [prodIP, oddSigOp, map_sub, LinearMap.sub_apply]
    have h1 : ip₁ (S₁ p.1) q.1 = ip₁ p.1 (S₁ q.1) := hS p.1 q.1
    have h2 : ip₃ (C p.1) q.2 = -ip₁ p.1 (B q.2) := hCB p.1 q.2
    have h3 : -ip₁ (B p.2) q.1 = ip₃ p.2 (C q.1) := by
      have hc := hCB q.1 p.2
      rw [hsym1 (B p.2) q.1, hsym3 p.2 (C q.1)]; linarith
    linarith
  · intro p
    simp only [oddSigOp, map_sub]
    exact Prod.ext (by abel) rfl
  · intro hSB hCS p
    have h1 : S₁ (B p.2) = 0 := congrFun (congrArg DFunLike.coe hSB) p.2
    have h2 : C (S₁ p.1) = 0 := congrFun (congrArg DFunLike.coe hCS) p.1
    simp only [oddSigOp, map_sub, h1, h2, sub_zero, zero_sub]
  · intro p hSB h1 h2 h3
    simp only [prodIP, oddSigOp, map_sub, LinearMap.sub_apply]
    have hsb0 : S₁ (B p.2) = 0 := congrFun (congrArg DFunLike.coe hSB) p.2
    have horth1 : ip₁ (S₁ p.1) (B p.2) = 0 := by
      rw [hS p.1 (B p.2), hsb0, map_zero]
    have horth2 : ip₁ (B p.2) (S₁ p.1) = 0 := by
      rw [hsym1, horth1]
    linarith
  · have h1 : ∫ t in (0 : ℝ)..1, (2 * t * a) = a := by
      calc ∫ t in (0 : ℝ)..1, (2 * t * a)
          = (2 * a) * ∫ t in (0 : ℝ)..1, t := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun t _ => by ring
        _ = (2 * a) * ((1 ^ 2 - 0 ^ 2) / 2) := by
              rw [integral_id]
        _ = a := by ring
    have h2 : ∫ t in (0 : ℝ)..1, (2 * t ^ 2 * b) = (2 / 3 : ℝ) * b := by
      calc ∫ t in (0 : ℝ)..1, (2 * t ^ 2 * b)
          = (2 * b) * ∫ t in (0 : ℝ)..1, t ^ 2 := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun t _ => by ring
        _ = (2 * b) * ((1 ^ 3 - 0 ^ 3) / 3) := by
              rw [integral_pow]; norm_num
        _ = (2 / 3 : ℝ) * b := by ring
    rw [intervalIntegral.integral_add
      (f := fun t : ℝ => 2 * t * a) (g := fun t : ℝ => 2 * t ^ 2 * b)
      ((continuous_const.mul continuous_id).mul continuous_const |>.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const |>.intervalIntegrable _ _),
      h1, h2]
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
