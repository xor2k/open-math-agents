import OMAStatements.S_mo_322204
import Mathlib

open Matrix
open scoped MatrixOrder

open Matrix
open scoped MatrixOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, hm, hn, A, B, D, hH, hJ⟩
  set H := fromBlocks A B Bᵀ D with hHdef
  set S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks 1 0 0 (-1) with hSdef
  have hJeq : fromBlocks (-A) (-B) Bᵀ D = -(S * H) := by
    simp [S, H, fromBlocks_multiply, fromBlocks_neg]
  have hSt : Sᵀ = S := by simp [S, fromBlocks_transpose]
  have hSS : S * S = 1 := by simp [S, fromBlocks_multiply]
  clear_value H S
  obtain ⟨X, hXsa, -, hX⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hH.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hH.posSemidef.nonneg)
  have hXt : Xᵀ = X := by
    have := hXsa.star_eq
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  set M := X * S * X with hMdef
  have hMh : M.IsHermitian := by
    show Mᴴ = M
    rw [conjTranspose_eq_transpose_of_trivial]
    simp [M, Matrix.mul_assoc, transpose_mul, hXt, hSt]
  have hdetX : IsUnit X.det := by
    have h1 := hH.det_pos
    rw [← hX, det_mul] at h1
    exact (isUnit_iff_ne_zero).2 (by intro h; rw [h] at h1; simp at h1)
  have hnot : ¬ M.PosSemidef := by
    intro hP
    set e : Fin m ⊕ Fin n → ℝ := Pi.single (Sum.inr ⟨0, hn⟩) 1
    have := hP.dotProduct_mulVec_nonneg (X⁻¹ *ᵥ e)
    have hXX : X * X⁻¹ = 1 := mul_nonsing_inv X hdetX
    have hXX' : X⁻¹ * X = 1 := nonsing_inv_mul X hdetX
    have hXinvt : (X⁻¹)ᵀ = X⁻¹ := by rw [transpose_nonsing_inv, hXt]
    have h1 : M *ᵥ (X⁻¹ *ᵥ e) = X *ᵥ (S *ᵥ e) := by
      rw [mulVec_mulVec, mulVec_mulVec]; simp [M, Matrix.mul_assoc, hXX]
    have h3 : X⁻¹ *ᵥ e = e ᵥ* X⁻¹ := by
      rw [← vecMul_transpose, hXinvt]
    have key : star (X⁻¹ *ᵥ e) ⬝ᵥ (M *ᵥ (X⁻¹ *ᵥ e)) = e ⬝ᵥ (S *ᵥ e) := by
      rw [h1, star_trivial, dotProduct_mulVec, h3, vecMul_vecMul, hXX', vecMul_one]
    rw [key] at this
    simp [e, hSdef, fromBlocks, Matrix.mulVec, dotProduct, Pi.single_apply] at this
    norm_num at this
  rw [hMh.posSemidef_iff_eigenvalues_nonneg] at hnot
  simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hnot
  obtain ⟨i, hi⟩ := hnot
  have hmem : hMh.eigenvalues i ∈ spectrum ℝ M := hMh.eigenvalues_mem_spectrum_real i
  have hmem2 : -hMh.eigenvalues i ∈ spectrum ℝ (-(S * H)) := by
    have h1 : -hMh.eigenvalues i ∈ spectrum ℝ (-M) := by
      rw [← spectrum.neg_eq]; simpa using hmem
    have h2 : -hMh.eigenvalues i ∈ spectrum ℝ (X * (-(S * X))) \ {0} := by
      refine ⟨?_, by simp; exact hi.ne⟩
      convert h1 using 2; simp [M, Matrix.mul_assoc]
    rw [spectrum.nonzero_mul_comm] at h2
    rw [show -(S * H) = (-(S * X)) * X by rw [← hX]; simp [Matrix.mul_assoc]]
    exact h2.1
  set c := -hMh.eigenvalues i
  have hc : 0 < c := by simp [c]; exact hi
  have hC : (c : ℂ) ∈ spectrum ℂ ((fromBlocks (-A) (-B) Bᵀ D).map (algebraMap ℝ ℂ)) := by
    rw [hJeq]
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det] at hmem2 ⊢
    intro hu; apply hmem2
    rw [isUnit_iff_ne_zero] at hu ⊢
    intro h0; apply hu
    have : (algebraMap ℂ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (c:ℂ) - (-(S * H)).map (algebraMap ℝ ℂ))
        = (algebraMap ℝ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) c - (-(S * H))).map (algebraMap ℝ ℂ) := by
      ext i j; simp [Matrix.algebraMap_matrix_apply, Matrix.map_apply]; split_ifs <;> simp
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have := hJ _ hC
  simp at this; linarith

