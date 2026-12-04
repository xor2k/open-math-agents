import OMAStatements.S_arxiv_1804_01480
import Mathlib

open OMA.S_arxiv_1804_01480

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480.main := by
  intro R _ d leibniz g h
  simp only [mul_inv_rev, Units.val_mul, leibniz, add_mul]
  have hh : (h : R) * ((h⁻¹ : Rˣ) : R) = 1 := by
    exact h.val_inv
  calc
    d (g : R) * (h : R) * (((h⁻¹ : Rˣ) : R) * ((g⁻¹ : Rˣ) : R)) +
        (g : R) * d (h : R) * (((h⁻¹ : Rˣ) : R) * ((g⁻¹ : Rˣ) : R)) =
        d (g : R) * ((h : R) * ((h⁻¹ : Rˣ) : R)) * ((g⁻¹ : Rˣ) : R) +
        ((g : R) * (d (h : R) * ((h⁻¹ : Rˣ) : R))) * ((g⁻¹ : Rˣ) : R) := by
      simp only [mul_assoc]
    _ = _ := by rw [hh, mul_one, add_comm]
