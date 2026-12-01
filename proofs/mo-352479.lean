import OMAStatements.S_mo_352479
import Mathlib.Algebra.Order.Star.Real

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  intro C inst
  classical
  have isoRefl (A : C) : IsIsomorphic A A := ⟨Iso.refl A⟩
  refine ⟨fun A B => (if A = B then 1 else 0) + (if IsIsomorphic A B then 1 else 0),
    ?_, ?_, ?_, ?_⟩
  · intro n a
    let classOf : C → Quotient (isIsomorphicSetoid C) := Quotient.mk _
    let f : Fin n → Quotient (isIsomorphicSetoid C) := fun i => classOf (a i)
    have class_eq (A B : C) : classOf A = classOf B ↔ IsIsomorphic A B :=
      ⟨Quotient.exact, @Quotient.sound C (isIsomorphicSetoid C) A B⟩
    -- As in Green65.green_65.R1.H1, pulling back a positive semidefinite kernel
    -- preserves positive semidefiniteness.
    have hGram : ((1 : Matrix _ _ ℝ).submatrix f f).PosSemidef :=
      Matrix.PosSemidef.one.submatrix f
    -- Adding the identity gives strict positivity, as in arxiv-2610.17393.
    convert Matrix.PosDef.one.add_posSemidef hGram using 1
    ext i j
    simp [Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply, f, class_eq,
      a.injective.eq_iff]
  · intro A
    simp [isoRefl, one_add_one_eq_two]
  · intro A B hne hiso
    simp [hne, hiso]
  · intro A B h
    have hne : A ≠ B := fun hab => h (hab ▸ isoRefl A)
    simp [hne, h]
