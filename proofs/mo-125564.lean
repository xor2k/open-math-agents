import OMAStatements.S_mo_125564
import Mathlib

theorem OMA.aux_two : OMA.S_mo_125564.CauchyTrig 2 := by
  intro μ ν h
  have hden : ∏ p : Fin 2 × Fin 2, 2 * Real.cos (μ p.1 - ν p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => mul_ne_zero two_ne_zero (h _ _))
  rw [eq_div_iff hden]
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [Matrix.det_fin_two, Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_two, Matrix.of_apply]
  simp
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem OMA.aux_three : OMA.S_mo_125564.CauchyTrig 3 := by
  intro μ ν h
  have hden : ∏ p : Fin 3 × Fin 3, 2 * Real.cos (μ p.1 - ν p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => mul_ne_zero two_ne_zero (h _ _))
  rw [eq_div_iff hden]
  have h00 := h 0 0
  have h01 := h 0 1
  have h02 := h 0 2
  have h10 := h 1 0
  have h11 := h 1 1
  have h12 := h 1 2
  have h20 := h 2 0
  have h21 := h 2 1
  have h22 := h 2 2
  simp only [Matrix.det_fin_three, Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_three, Matrix.of_apply]
  simp
  field_simp
  simp only [Real.cos_sub, Real.sin_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := ⟨OMA.aux_two, OMA.aux_three⟩
