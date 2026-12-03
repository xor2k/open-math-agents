import OMAStatements.S_mo_304070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [OMA.S_mo_304070.pairing]
    ring
  · intro u v w
    simp only [OMA.S_mo_304070.pairing, OMA.S_mo_304070.mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro u hu
    have h0 : u 0 = 0 := by
      have := hu ![0, 0, 0, 1]
      simpa [OMA.S_mo_304070.pairing] using this
    have h1 : u 1 = 0 := by
      have := hu ![0, 0, 1, 0]
      simpa [OMA.S_mo_304070.pairing] using this
    have h2 : u 2 = 0 := by
      have := hu ![0, 1, 0, 0]
      simpa [OMA.S_mo_304070.pairing] using this
    have h3 : u 3 = 0 := by
      have := hu ![1, 0, 0, 0]
      simpa [OMA.S_mo_304070.pairing] using this
    ext i
    fin_cases i <;> assumption
