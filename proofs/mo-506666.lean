import OMAStatements.S_mo_506666
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_506666.main := by
  intro h
  open scoped CategoryTheory.SemilatticeInf in
  obtain ⟨t⟩ := h Prop
  have f : ((True : Prop) ⊗ (False : Prop) ⟶ (False : Prop) ⊗ (False : Prop)) :=
    homOfLE (by show True ⊓ False ≤ False ⊓ False; simp)
  have := (t.tr (A := True) (B := False) False f).le
  exact this trivial
