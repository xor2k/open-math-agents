import OMAStatements.S_mo_309239
import Mathlib

open OMA.S_mo_309239

theorem OMA.solution : type_of% @OMA.S_mo_309239.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Vanishing 0-jet, 1-jet, and exact 2-jet = 2 B^2
    intro n B i j
    have hfn : (fun t : ℂ => kuranishiPsi (t • B) i j) = fun t : ℂ => t ^ 2 * (B * B) i j :=
      funext fun t => by
        unfold kuranishiPsi
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.smul_apply, smul_eq_mul]
    have hd1_fn : deriv (fun t : ℂ => kuranishiPsi (t • B) i j) =
        fun t : ℂ => 2 * t * (B * B) i j := funext fun t => by
      rw [hfn]
      have h := (hasDerivAt_pow 2 t).mul_const ((B * B) i j)
      simp [h.deriv]
    have hd1 : deriv (fun t : ℂ => kuranishiPsi (t • B) i j) 0 = 0 := by
      rw [hd1_fn]; simp
    have hd2 : deriv (deriv (fun t : ℂ => kuranishiPsi (t • B) i j)) 0 = 2 * (B * B) i j := by
      rw [hd1_fn]
      have h := ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).mul_const ((B * B) i j)
      simp [h.deriv]
    exact ⟨by unfold kuranishiPsi; exact Matrix.zero_mul 0, hd1, hd2⟩
  · -- (2) Trace-free Lie bracket
    intro n A B
    unfold matBracket
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]
  · -- (3) GL_n(C) gauge equivariance
    intro n A B g hg
    have hgi : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hg
    refine ⟨?_, ?_⟩
    · unfold kuranishiPsi
      calc (g * A * g⁻¹) * (g * A * g⁻¹)
          = g * A * (g⁻¹ * g) * A * g⁻¹ := by simp only [Matrix.mul_assoc]
        _ = g * (A * A) * g⁻¹ := by rw [hgi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · unfold matBracket
      calc (g * A * g⁻¹) * (g * B * g⁻¹) - (g * B * g⁻¹) * (g * A * g⁻¹)
          = g * A * (g⁻¹ * g) * B * g⁻¹ - g * B * (g⁻¹ * g) * A * g⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = g * (A * B) * g⁻¹ - g * (B * A) * g⁻¹ := by
              rw [hgi, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = g * (A * B - B * A) * g⁻¹ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
  · -- (4) Concrete nilpotent vector E in psi^{-1}(0)
    dsimp only
    refine ⟨fun h => ?_, fun t => ?_⟩
    · have := congr_fun (congr_fun h 0) 1
      simp at this
    · unfold kuranishiPsi
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hE2 : (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) * (Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hE2, smul_zero]
