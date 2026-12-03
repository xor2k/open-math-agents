import OMAStatements.S_mo_387001
import Mathlib

open OMA.S_mo_387001

private lemma det_columns_swap (a b c : V) :
    (columns a b c).det = -(columns b a c).det := by
  simp [columns, Matrix.det_fin_three]
  ring

private lemma det_columns_self (a c : V) :
    (columns a a c).det = 0 := by
  simp [columns, Matrix.det_fin_three]

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  constructor
  · unfold F
    have h : (fun p => (columns (X p) (Y p) (Z p)).det) =
        fun p => -(columns (Y p) (X p) (Z p)).det :=
      funext fun p => det_columns_swap (X p) (Y p) (Z p)
    rw [h]
    exact MeasureTheory.integral_neg _
  · unfold F
    simp_rw [det_columns_self]
    simp
