import OMAStatements.S_mo_379949
import Mathlib

open OMA.S_mo_379949
open Matrix

lemma gramLeft {r : Type*} [Fintype r] [DecidableEq r]
    (G : Matrix r r ℂ) (h : IsUnit G.det) : G⁻¹ * G = 1 := by
  exact Matrix.nonsing_inv_mul G h

lemma gramRight {r : Type*} [Fintype r] [DecidableEq r]
    (G : Matrix r r ℂ) (h : IsUnit G.det) : G * G⁻¹ = 1 := by
  exact Matrix.mul_nonsing_inv G h

lemma gramStar {r : Type*} [Fintype r] [DecidableEq r]
    (G : Matrix r r ℂ) : Matrix.conjTranspose G⁻¹ = (Matrix.conjTranspose G)⁻¹ := by
  exact Matrix.conjTranspose_nonsing_inv G

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  let G := Matrix.conjTranspose B * B
  let H := C * Matrix.conjTranspose C
  let L := G⁻¹ * Matrix.conjTranspose B
  let R := Matrix.conjTranspose C * H⁻¹
  have hL : L * B = 1 := by
    change (G⁻¹ * Matrix.conjTranspose B) * B = 1
    rw [Matrix.mul_assoc]
    exact gramLeft G hB
  have hR : C * R = 1 := by
    change C * (Matrix.conjTranspose C * H⁻¹) = 1
    rw [← Matrix.mul_assoc]
    exact gramRight H hC
  have hG : Matrix.conjTranspose G = G := by
    simp [G, Matrix.conjTranspose_mul]
  have hH : Matrix.conjTranspose H = H := by
    simp [H, Matrix.conjTranspose_mul]
  have hBL : Matrix.conjTranspose (B * L) = B * L := by
    simp [L, Matrix.conjTranspose_mul, gramStar, hG, Matrix.mul_assoc]
  have hRC : Matrix.conjTranspose (R * C) = R * C := by
    simp [R, Matrix.conjTranspose_mul, gramStar, hH, Matrix.mul_assoc]
  have hX : Matrix.conjTranspose C * H⁻¹ * G⁻¹ * Matrix.conjTranspose B = R * L := by
    simp only [L, R, Matrix.mul_assoc]
  change IsMoorePenrose (B * C)
    (Matrix.conjTranspose C * H⁻¹ * G⁻¹ * Matrix.conjTranspose B)
  rw [hX]
  have hAX : (B * C) * (R * L) = B * L := by
    rw [Matrix.mul_assoc B C, ← Matrix.mul_assoc C R, hR, Matrix.one_mul]
  have hXA : (R * L) * (B * C) = R * C := by
    rw [Matrix.mul_assoc R L, ← Matrix.mul_assoc L B, hL, Matrix.one_mul]
  refine ⟨?_, ?_, by rw [hAX, hBL], by rw [hXA, hRC]⟩
  · rw [hAX, Matrix.mul_assoc B L, ← Matrix.mul_assoc L B, hL, Matrix.one_mul]
  · rw [hXA, Matrix.mul_assoc R C, ← Matrix.mul_assoc C R, hR, Matrix.one_mul]
