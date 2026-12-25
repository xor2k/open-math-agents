import OMAStatements.S_mo_497797
import Mathlib

open TensorProduct CategoryTheory MonoidalCategory OMA.S_mo_497797

theorem OMA.solution : type_of% @OMA.S_mo_497797.main := by
  refine ⟨?_, ?_⟩
  · intro R S T R' S' T' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N _ _ _ _
    let a : T' ⊗[T] (T ⊗[R] M) ≃ₗ[T'] T' ⊗[R'] (R' ⊗[R] M) :=
      (AlgebraTensorModule.cancelBaseChange R T T' T' M).trans
        (AlgebraTensorModule.cancelBaseChange R R' T' T' M).symm
    let b : T' ⊗[T] (T ⊗[S] N) ≃ₗ[T'] T' ⊗[S'] (S' ⊗[S] N) :=
      (AlgebraTensorModule.cancelBaseChange S T T' T' N).trans
        (AlgebraTensorModule.cancelBaseChange S S' T' T' N).symm
    refine ⟨(AlgebraTensorModule.distribBaseChange T T' (T ⊗[R] M) (T ⊗[S] N)).trans
      (TensorProduct.congr a b), fun m n => ?_⟩
    simp [a, b, AlgebraTensorModule.distribBaseChange]
  · intro B _ C _ _ pull _ comp X W Y Z XW YZ p1 p2 q1 q2 f g h h1 h2 F G
    have i1 : pull p1 ⋙ pull h ≅ pull f ⋙ pull q1 :=
      (comp h p1).symm ≪≫ eqToIso (by rw [h1]) ≪≫ comp q1 f
    have i2 : pull p2 ⋙ pull h ≅ pull g ⋙ pull q2 :=
      (comp h p2).symm ≪≫ eqToIso (by rw [h2]) ≪≫ comp q2 g
    exact ⟨(Functor.Monoidal.μIso (pull h) _ _).symm ≪≫
      tensorIso (i1.app F) (i2.app G)⟩
