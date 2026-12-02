import OMAStatements.S_arxiv_2203_05404
import Mathlib

namespace XS2203

open Matrix

variable {r : ℕ}

lemma ui {M : Matrix (Fin r) (Fin r) ℝ} (h : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 h)

lemma iu {M : Matrix (Fin r) (Fin r) ℝ} (h : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).1 h)

lemma factor (α : ℝ) {x : Matrix (Fin r) (Fin r) ℝ} (y : Matrix (Fin r) (Fin r) ℝ) (hx : x.PosDef) :
    1 + α • (x * y) = x * (x⁻¹ + α • y) := by
  rw [Matrix.mul_add, ui hx.isUnit, mul_smul_comm]

lemma unitR {α : ℝ} (hα : 0 < α) {x y : Matrix (Fin r) (Fin r) ℝ} (hx : x.PosDef) (hy : y.PosDef) :
    IsUnit (1 + α • (x * y)) := by
  rw [factor α y hx]
  exact hx.isUnit.mul (hx.inv.add (hy.smul hα)).isUnit

lemma pd1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x y : Matrix (Fin r) (Fin r) ℝ}
    (hx : x.PosDef) (hy : y.PosDef) :
    (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y))).PosDef := by
  set A := x⁻¹ + α • y with hAdef
  have hA : A.PosDef := hx.inv.add (hy.smul hα)
  have e : y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) = y * A⁻¹ * (x⁻¹ + β • y) := by
    rw [factor α y hx, factor β y hx, Matrix.mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc x⁻¹ x, iu hx.isUnit, one_mul]
  rw [e]
  rcases le_or_gt α β with hab | hab
  · have e2 : x⁻¹ + β • y = A + (β - α) • y := by
      rw [hAdef, sub_smul]; abel
    have e3 : y * A⁻¹ * (A + (β - α) • y) = y + (β - α) • (yᴴ * A⁻¹ * y) := by
      rw [Matrix.mul_add, mul_assoc, iu hA.isUnit, mul_one, hy.isHermitian.eq, mul_smul_comm]
    rw [e2, e3]
    exact hy.add_posSemidef ((hA.inv.posSemidef.conjTranspose_mul_mul_same y).smul (by linarith))
  · have e2 : x⁻¹ + β • y = (β / α) • A + ((α - β) / α) • x⁻¹ := by
      rw [hAdef, smul_add, smul_smul, div_mul_cancel₀ _ hα.ne', add_right_comm, ← add_smul,
        show β / α + (α - β) / α = 1 by field_simp; ring, one_smul]
    have hG : (y * A⁻¹ * x⁻¹).PosDef := by
      have hB : (y⁻¹ + α • x).PosDef := hy.inv.add (hx.smul hα)
      have e4 : y⁻¹ + α • x = x * A * y⁻¹ := by
        rw [← factor α y hx, Matrix.add_mul, one_mul, smul_mul_assoc, mul_assoc, ui hy.isUnit, mul_one]
      have e5 : y * A⁻¹ * x⁻¹ = (y⁻¹ + α • x)⁻¹ := by
        rw [e4, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
          Matrix.nonsing_inv_nonsing_inv y ((Matrix.isUnit_iff_isUnit_det y).1 hy.isUnit), mul_assoc]
      rw [e5]; exact hB.inv
    have e3 : y * A⁻¹ * ((β / α) • A + ((α - β) / α) • x⁻¹) =
        (β / α) • y + ((α - β) / α) • (y * A⁻¹ * x⁻¹) := by
      rw [Matrix.mul_add, mul_smul_comm, mul_smul_comm, mul_assoc, iu hA.isUnit, mul_one]
    rw [e2, e3]
    exact (hy.smul (div_pos hβ hα)).add (hG.smul (div_pos (by linarith) hα))

lemma comm1 (c : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) : (1 + c • (x * y)) * x = x * (1 + c • (y * x)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc]

lemma cancelL {M N : Matrix (Fin r) (Fin r) ℝ} (x : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M)
    (h : M * x = x * N) : M⁻¹ * x * N = x := by
  rw [mul_assoc, ← h, ← mul_assoc, iu hM, one_mul]

lemma cancelR {M N : Matrix (Fin r) (Fin r) ℝ} (x : Matrix (Fin r) (Fin r) ℝ) (hN : IsUnit N)
    (h : M * x = x * N) : M * x * N⁻¹ = x := by
  rw [h, mul_assoc, ui hN, mul_one]

end XS2203

open XS2203 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05404.main := by
  intro r α β hα hβ _ x y hx hy
  refine ⟨pd1 hα hβ hx hy, pd1 hβ hα hy hx, ?_⟩
  have hR := unitR hα hx hy
  have hS := unitR hβ hx hy
  have hP := unitR hβ hy hx
  have hQ := unitR hα hy hx
  set u := y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)) with hu
  set v := x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)) with hv
  have huv : u * v = y * x := by
    have h1 := cancelR x hP (comm1 β x y)
    have h2 := cancelL x hR (comm1 α x y)
    calc u * v = y * ((1 + α • (x * y))⁻¹ * ((1 + β • (x * y)) * x * (1 + β • (y * x))⁻¹) *
        (1 + α • (y * x))) := by simp only [hu, hv, mul_assoc]
      _ = y * x := by rw [h1, h2]
  have hvu : v * u = x * y := by
    have h1 := cancelR y hR (comm1 α y x)
    have h2 := cancelL y hP (comm1 β y x)
    calc v * u = x * ((1 + β • (y * x))⁻¹ * ((1 + α • (y * x)) * y * (1 + α • (x * y))⁻¹) *
        (1 + β • (x * y))) := by simp only [hu, hv, mul_assoc]
      _ = x * y := by rw [h1, h2]
  show (v * (1 + α • (u * v))⁻¹ * (1 + β • (u * v)), u * (1 + β • (v * u))⁻¹ * (1 + α • (v * u))) = (x, y)
  rw [huv, hvu, hu, hv]
  simp only [mul_assoc]
  rw [← mul_assoc (1 + α • (y * x)) (1 + α • (y * x))⁻¹, ui hQ, one_mul, iu hP, mul_one,
    ← mul_assoc (1 + β • (x * y)) (1 + β • (x * y))⁻¹, ui hS, one_mul, iu hR, mul_one]
