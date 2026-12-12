import OMAStatements.S_mo_301761
import Mathlib.Algebra.Group.Action.End

open OMA.S_mo_301761

namespace ProjectiveAction

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev V := {v : Fin 2 → ℚ // v ≠ 0}

def M (A : G) : Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A.val

lemma M_one : M 1 = 1 := by
  unfold M
  rw [Units.val_one, map_one]

lemma M_mul (A B : G) : M (A * B) = M A * M B := by
  unfold M
  rw [Units.val_mul, map_mul]

def liftVec (A : G) (v : V) : V :=
  ⟨(M A).mulVec v.val, by
    intro h
    apply v.property
    have e := congrArg (M A⁻¹).mulVec h
    rwa [Matrix.mulVec_mulVec, ← M_mul, inv_mul_cancel, M_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at e⟩

def act (A : G) : P1Q → P1Q :=
  Quotient.map (liftVec A) (by
    intro u v h
    obtain ⟨c, hc, he⟩ := h
    exact ⟨c, hc, by simp only [liftVec, he, Matrix.mulVec_smul]⟩)

instance action : MulAction G P1Q where
  smul := act
  one_smul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk ratProjSetoid (liftVec 1 v) = Quotient.mk ratProjSetoid v
      apply congrArg (Quotient.mk ratProjSetoid)
      apply Subtype.ext
      simp [liftVec, M_one]
  mul_smul := by
    intro A B x
    induction x using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk ratProjSetoid (liftVec (A * B) v) =
        Quotient.mk ratProjSetoid (liftVec A (liftVec B v))
      apply congrArg (Quotient.mk ratProjSetoid)
      apply Subtype.ext
      simp only [liftVec, M_mul, Matrix.mulVec_mulVec]

end ProjectiveAction

open ProjectiveAction

theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  refine ⟨by decide, by decide, MulAction.toPermHom G P1Q, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk ratProjSetoid (liftVec (-1) v) = Quotient.mk ratProjSetoid v
      apply Quotient.sound
      refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
      have hm : M (-1) = -1 := by
        unfold M
        change (Int.castRingHom ℚ).mapMatrix (-1 : Matrix (Fin 2) (Fin 2) ℤ) = _
        rw [map_neg, map_one]
      simp [liftVec, hm, Matrix.neg_mulVec]
  · intro A v hv
    rfl
