import OMAStatements.S_mo_188580
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_188580.main := by
  intro C _ _ gen thick hret hgen happ X
  obtain ⟨Y, Z, p, q, hY, hZ, hex⟩ := happ X
  have h1 : 𝟙 Z = 0 := hgen Z hZ
  have hq : q = 0 := by
    rw [← Category.comp_id q, h1, Limits.comp_zero]
  obtain ⟨i, hi⟩ := hex (𝟙 X) (by rw [hq, Limits.comp_zero])
  exact hret X Y hY i p hi
