import OMAStatements.S_mo_231678
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A hA hS
  refine ⟨fun _ => 0, fun _ => Matrix.isHermitian_zero, fun μ _ => ?_⟩
  simp only [smul_zero, sub_zero]
  rw [show blockDiagonal (fun _ : N => (1 : Matrix M M ℂ)) = 1 from blockDiagonal_one, mul_one]
  have hmem : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hv : (1 - A.map Complex.ofReal) *ᵥ (fun _ => (1 : ℂ)) = 0 := by
      rw [sub_mulVec, one_mulVec]
      ext i
      simp only [Pi.sub_apply, mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.zero_apply]
      rw [← Complex.ofReal_sum, hS i, Complex.ofReal_one, sub_self]
    have h1 : ((u⁻¹ : (Matrix (M × N) (M × N) ℂ)ˣ) : Matrix _ _ ℂ) * ((u : (Matrix (M × N) (M × N) ℂ)ˣ) : Matrix (M × N) (M × N) ℂ) = 1 := by
      simp
    have h2 := congrArg (fun X => X *ᵥ (fun _ => (1 : ℂ))) h1
    simp only [← mulVec_mulVec, hu, hv, mulVec_zero, one_mulVec] at h2
    have h0 := congrFun h2 (Classical.arbitrary _)
    simp at h0
  have := le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) => (‖k‖₊ : ENNReal)) 1 hmem
  simpa [spectralRadius] using this
