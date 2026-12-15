import OMAStatements.S_mo_157543
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic

open OMA.S_mo_157543

namespace QuandleProof

private abbrev asGroup (A : AbGroup) : AddCommGroup A.Carrier := by
  let _ : Zero A.Carrier := ⟨A.zero⟩
  let _ : Add A.Carrier := ⟨A.add⟩
  let _ : Neg A.Carrier := ⟨A.neg⟩
  exact {
    add_assoc := A.add_assoc
    add_comm := A.add_comm
    zero_add := A.zero_add
    add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
    neg_add_cancel := fun a => (A.add_comm (A.neg a) a).trans (A.add_neg_cancel a)
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

private theorem boundary (Q : Quandle) (A : AbGroup)
    (φ : Q.Carrier → Q.Carrier → A.Carrier) (hφ : ∀ x, φ x x = A.zero) :
    IsQuandle3Cocycle Q A (coboundary2 Q A φ) := by
  let _ := asGroup A
  have ha : A.add = fun x y : A.Carrier => x + y := rfl
  have hn : A.neg = fun x : A.Carrier => -x := rfl
  have hz : A.zero = (0 : A.Carrier) := rfl
  constructor
  · intro x y
    simp only [coboundary2, Q.idem, hφ, ha, hn, hz]
    abel
  · intro x y
    simp only [coboundary2, Q.idem, ha, hn, hz]
    abel
  · intro p q r s
    simp only [coboundary2, ← Q.self_distrib, ha, hn]
    abel

private abbrev R3 : Quandle where
  Carrier := Fin 3
  act x y := -(x + y)
  invAct x y := -(x + y)
  idem := by decide
  right_inv := by decide
  left_inv := by decide
  self_distrib := by decide

private abbrev Z3 : AbGroup where
  Carrier := Fin 3
  zero := 0
  add := (· + ·)
  neg := (-·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

private def theta (x y z : Fin 3) : Fin 3 :=
  if y = z then 0 else (x - y) * z

private def cycle : List (Fin 3 × Fin 3 × Fin 3 × Bool) :=
  [(0, 2, 0, true), (0, 1, 2, true)]

private theorem cocycle : IsQuandle3Cocycle R3 Z3 theta :=
  ⟨by decide, by decide, by decide⟩

private theorem vanishes (φ : Fin 3 → Fin 3 → Fin 3) (hφ : ∀ x, φ x x = 0) :
    boltzmannWeight R3 Z3 (coboundary2 R3 Z3 φ) cycle = Z3.zero := by
  change ((φ 0 0 + -φ 1 0) + (-φ 0 2 + φ 0 1)) +
    (((φ 0 2 + -φ 2 2) + (-φ 0 1 + φ 1 0)) + 0) = 0
  rw [hφ 0, hφ 2]
  abel

end QuandleProof

open QuandleProof

theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨boundary, ?_, ?_⟩
  · intro Q A θ hθ
    refine ⟨?_, ?_, ?_⟩
    · intro p q r s rest
      simp only [boltzmannWeight, if_true, ← A.add_assoc, hθ.cocycle]
    · intro x y sgn rest
      have hn : A.neg A.zero = A.zero :=
        (A.zero_add (A.neg A.zero)).symm.trans (A.add_neg_cancel A.zero)
      simp [boltzmannWeight, hθ.degen_left, hθ.degen_right, hn, A.zero_add]
    · intro pts h
      cases pts with
      | nil => exact absurd rfl h
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  · have hw : boltzmannWeight R3 Z3 theta cycle ≠ Z3.zero := by decide
    refine ⟨R3, Z3, theta, cycle, cocycle, hw, vanishes, ?_⟩
    rintro ⟨φ, hφ, heq⟩
    have e : coboundary2 R3 Z3 φ = theta := funext fun x => funext fun y => funext (heq x y)
    exact hw (e ▸ vanishes φ hφ)
