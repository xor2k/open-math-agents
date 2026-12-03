import OMAStatements.S_mo_229254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have h1 := h 1
    have h2 := h (-1)
    have h3 := h 2
    have h4 := h (-2)
    have e1 : a1 = -(r+p) - 5 := by linear_combination -((-1/6:ℂ) * h1 + (-1/6:ℂ) * h2 + (1/24:ℂ) * h3 + (1/24:ℂ) * h4)
    have e2 : a2 = p*r+q-9 := by linear_combination (-1/6:ℂ) * h1 + (1/6:ℂ) * h2 + (1/12:ℂ) * h3 + (-1/12:ℂ) * h4
    have e3 : a3 = -(p+q*r-1) - 10 := by linear_combination -((2/3:ℂ) * h1 + (2/3:ℂ) * h2 + (-1/24:ℂ) * h3 + (-1/24:ℂ) * h4)
    have e4 : a4 = q-r-5 := by linear_combination (2/3:ℂ) * h1 + (-2/3:ℂ) * h2 + (-1/12:ℂ) * h3 + (1/12:ℂ) * h4
    subst e1 e2 e3 e4
    unfold OMA.S_mo_229254.P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have h1 := h 1
    have h2 := h (-1)
    have h3 := h 2
    have h4 := h (-2)
    have h5 := h 3
    have e1 : a1 = -(p+r) - 6 := by linear_combination -((1/12:ℂ) * h1 + (1/24:ℂ) * h2 + (-1/24:ℂ) * h3 + (-1/120:ℂ) * h4 + (1/120:ℂ) * h5)
    have e2 : a2 = s+p*r+q-15 := by linear_combination (-1/6:ℂ) * h1 + (-1/6:ℂ) * h2 + (1/24:ℂ) * h3 + (1/24:ℂ) * h4
    have e3 : a3 = -(p*s+q*r-2) - 20 := by linear_combination -((-7/12:ℂ) * h1 + (-1/24:ℂ) * h2 + (7/24:ℂ) * h3 + (-1/24:ℂ) * h4 + (-1/24:ℂ) * h5)
    have e4 : a4 = q*s-p-r-15 := by linear_combination (2/3:ℂ) * h1 + (2/3:ℂ) * h2 + (-1/24:ℂ) * h3 + (-1/24:ℂ) * h4
    have e5 : a5 = q+s-6 := by linear_combination -((1:ℂ) * h1 + (-1/2:ℂ) * h2 + (-1/4:ℂ) * h3 + (1/20:ℂ) * h4 + (1/30:ℂ) * h5)
    subst e1 e2 e3 e4 e5
    unfold OMA.S_mo_229254.P6
    ring
