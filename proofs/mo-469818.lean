import OMAStatements.S_mo_469818
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  refine ⟨?_, ?_⟩
  · intro n hn P hP U₁ h₁ U₂ h₂ hsum
    have hdet : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, (U.conjTranspose * P * U).det = P.det := by
      intro U hU
      have h1 : U.conjTranspose * U = 1 := by
        have := (Matrix.mem_unitaryGroup_iff'.mp hU)
        rwa [← Matrix.star_eq_conjTranspose]
      have h2 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one] at h2
      rw [Matrix.det_mul, Matrix.det_mul]
      calc U.conjTranspose.det * P.det * U.det = (U.conjTranspose.det * U.det) * P.det := by ring
        _ = P.det := by rw [h2, one_mul]
    have heq : U₁.conjTranspose * P * U₁ = -(U₂.conjTranspose * P * U₂) := eq_neg_of_add_eq_zero_left hsum
    have := congrArg Matrix.det heq
    rw [hdet U₁ h₁, Matrix.det_neg, hdet U₂ h₂] at this
    simp only [Fintype.card_fin, hn.neg_one_pow] at this
    apply hP
    have : (2 : ℂ) * P.det = 0 := by linear_combination this
    simpa using this
  · intro U₁ h₁ U₂ h₂ h
    have hA : U₁ * U₁.conjTranspose = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp h₁
    have hB : U₂ * U₂.conjTranspose = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp h₂
    have hX := h !![0, 1; 1, 0] (by simp)
    have hZ := h !![1, 0; 0, -1] (by simp)
    have hXZ := h !![0, -1; 1, 0] (by simp)
    have key : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U * U.conjTranspose = 1 → ∀ X Z : Matrix (Fin 2) (Fin 2) ℂ,
        U.conjTranspose * X * U * (U.conjTranspose * Z * U) = U.conjTranspose * (X * Z) * U := by
      intro U hU X Z
      calc _ = U.conjTranspose * X * (U * U.conjTranspose) * Z * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0] with hXd
    set Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1] with hZd
    have hXZd : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = X * Z := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hXd, hZd, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hXZd] at hXZ
    have mX := eq_neg_of_add_eq_zero_left hX
    have mZ := eq_neg_of_add_eq_zero_left hZ
    have k1 := key U₁ hA X Z
    have k2 := key U₂ hB X Z
    rw [mX, mZ, neg_mul_neg] at k1
    rw [← k2] at hXZ
    rw [← k1] at hXZ
    have h0 : U₂.conjTranspose * (X * Z) * U₂ = 0 := by
      rw [← k2]
      have : (2 : ℂ) • (U₂.conjTranspose * X * U₂ * (U₂.conjTranspose * Z * U₂)) = 0 := by
        rw [two_smul]; exact hXZ
      simpa using this
    have h1 : X * Z = 0 := by
      calc X * Z = (U₂ * U₂.conjTranspose) * (X * Z) * (U₂ * U₂.conjTranspose) := by rw [hB]; simp
        _ = U₂ * (U₂.conjTranspose * (X * Z) * U₂) * U₂.conjTranspose := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h1
    simp [hXd, hZd, Matrix.mul_apply, Fin.sum_univ_two] at h2
