import OMAStatements.S_mo_288338
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_288338

namespace RybaProof

variable (V : F2Space)

theorem rightZero (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem cancel (x y z : V.Carrier) : V.add x z = V.add y z ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun w => V.add w z) h
    simpa only [V.add_assoc, V.add_self, rightZero] using e
  · intro h
    rw [h]

theorem vanish (x y : V.Carrier) : V.add x y = V.zero ↔ y = x := by
  rw [V.add_comm, ← cancel V y x x, V.add_self]

theorem rearrange (a b c d e f g h : V.Carrier) :
    V.add (V.add (V.add a b) c) d = V.add (V.add (V.add e f) g) h ↔
    V.add d h = V.add (V.add (V.add a e) (V.add b f)) (V.add c g) := by
  let _ : Std.Associative V.add := ⟨V.add_assoc⟩
  let _ : Std.Commutative V.add := ⟨V.add_comm⟩
  rw [← vanish V, ← vanish V _ (V.add d h)]
  apply iff_of_eq
  congr 1
  ac_rfl

theorem direct (I : Type) (S : RybaAxisSystem V I) (t u : I) :
    rybaMul S (zeroLam V I) t u = rybaMul S (zeroLam V I) u t ↔
      (S.form.B (S.axis t) (S.axis u) = false →
        V.add (S.act t (S.axis u)) (S.axis u) = V.add (S.act u (S.axis t)) (S.axis t)) ∧
      (S.form.B (S.axis t) (S.axis u) = true →
        S.act t (S.axis u) = S.act u (S.axis t)) := by
  unfold rybaMul zeroLam f2Smul
  rw [S.form.symm (S.axis u) (S.axis t)]
  cases S.form.B (S.axis t) (S.axis u) <;> simp [rightZero, V.add_assoc]
  rw [V.add_comm (S.axis u) (S.axis t), cancel]

set_option maxHeartbeats 1000000 in
theorem prod3 (x y : Fin 3 → Bool) :
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y = fun _ => s3Form.B x y := by
  have table : rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)) =
      (fun (t u : Fin 3) (_ : Fin 3) => decide (t ≠ u)) := by
    funext t u i
    fin_cases t <;> fin_cases u <;> fin_cases i <;> rfl
  rw [table]
  funext i
  simp [extMul, extMul.loopX, extMul.loopX.loopY, f2Smul, f2VecSpace, s3Form, ite_apply]
  generalize x 0 = a, x 1 = b, x 2 = c, y 0 = e, y 1 = f, y 2 = g
  revert a b c e f g
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem prod4 (x y : Fin 4 → Bool) :
    extMul (rybaMul d8System d8DirectLam) x y = fun _ => d8Form.B x y := by
  have table : rybaMul d8System d8DirectLam =
      (fun (t u : Fin 4) (_ : Fin 4) => decide (t.val % 2 ≠ u.val % 2)) := by
    funext t u i
    fin_cases t <;> fin_cases u <;> fin_cases i <;> rfl
  rw [table]
  funext i
  simp [extMul, extMul.loopX, extMul.loopX.loopY, f2Smul, f2VecSpace, d8Form, ite_apply]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, y 0 = e, y 1 = f, y 2 = g, y 3 = h
  revert a b c d e f g h
  decide +kernel

end RybaProof

open RybaProof

theorem OMA.solution : type_of% @OMA.S_mo_288338.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V I S lam t
    rw [rybaMul, S.axis_fixed, V.add_self, V.zero_add, vanish]
  · intro V I S lam t u
    unfold rybaMul
    rw [rearrange, S.form.symm (S.axis t) (S.axis u)]
    cases S.form.B (S.axis u) (S.axis t) <;> simp [f2Smul, V.add_self]
  · intro V I S
    apply and_congr
    · apply forall_congr'
      intro t
      rw [rybaMul, S.axis_fixed, V.add_self, V.zero_add, zeroLam, rightZero]
    · exact forall_congr' fun t => forall_congr' fun u => direct V I S t u
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [prod3, prod3]
      exact funext fun _ => s3Form.symm x y
    · intro x
      rw [prod3]
      funext i
      dsimp only [s3Form, f2VecSpace]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl
    · intro t x y
      erw [prod3, prod3]
      exact funext fun _ => ((s3System).act_form t x y).symm
    · intro x y z
      rw [prod3, prod3]
      funext i
      generalize s3Form.B x y = b
      dsimp only [s3Form, f2VecSpace]
      cases b <;> cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;> rfl
    · intro h
      exact Bool.noConfusion (congrFun h 0 : true = false)
  · refine ⟨0, 1, ?_⟩
    intro h
    exact Bool.noConfusion (congrFun h 3 : true = false)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [prod4, prod4]
      exact funext fun _ => d8Form.symm x y
    · intro x
      rw [prod4]
      funext i
      dsimp only [d8Form, f2VecSpace]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨3, by decide⟩ <;> rfl
    · intro t x y
      erw [prod4, prod4]
      exact funext fun _ => ((d8System).act_form t x y).symm
    · intro x y z
      rw [prod4, prod4]
      funext i
      generalize d8Form.B x y = b
      cases b <;> rfl
    · intro h
      exact Bool.noConfusion (congrFun h 0 : true = false)
