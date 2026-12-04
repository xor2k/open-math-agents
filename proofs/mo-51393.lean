import OMAStatements.S_mo_51393
import Mathlib

open OMA.S_mo_51393

namespace OMA.Mo51393

lemma circle_inverses (c : Comult Unit) (hc : CoH c) :
    LeftInv c ∧ RightInv c := by
  let e : Word Unit ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  let a : Word (Bool × Unit) →* Multiplicative ℤ :=
    e.toMonoidHom.comp (sub FreeGroup.of (fun _ => 1))
  let b : Word (Bool × Unit) →* Multiplicative ℤ :=
    e.toMonoidHom.comp (sub (fun _ => 1) FreeGroup.of)
  let f : Unit → Word Unit := fun i => (FreeGroup.of i)⁻¹
  have hleft : e.toMonoidHom.comp (sub f FreeGroup.of) = a⁻¹ * b := by
    apply FreeGroup.ext_hom
    rintro ⟨side, i⟩
    cases side <;> simp [a, b, f, sub]
  have hright : e.toMonoidHom.comp (sub FreeGroup.of f) = a * b⁻¹ := by
    apply FreeGroup.ext_hom
    rintro ⟨side, i⟩
    cases side <;> simp [a, b, f, sub]
  have ha (i : Unit) : a (c i) = e (FreeGroup.of i) := by
    change e (sub FreeGroup.of (fun _ => 1) (c i)) = e (FreeGroup.of i)
    rw [(hc i).1]
  have hb (i : Unit) : b (c i) = e (FreeGroup.of i) := by
    change e (sub (fun _ => 1) FreeGroup.of (c i)) = e (FreeGroup.of i)
    rw [(hc i).2]
  constructor
  · refine ⟨f, ?_⟩
    intro i
    apply e.injective
    change (e.toMonoidHom.comp (sub f FreeGroup.of)) (c i) = e 1
    rw [hleft]
    simp [ha i, hb i]
  · refine ⟨f, ?_⟩
    intro i
    apply e.injective
    change (e.toMonoidHom.comp (sub FreeGroup.of f)) (c i) = e 1
    rw [hright]
    simp [ha i, hb i]

def mixedWord {G : Type*} [Group G] (a b c d : G) : G :=
  a * b * (a * d * a⁻¹ * d⁻¹) * (b * c * b⁻¹ * c⁻¹) ^ 2

def counterexample : Comult Bool
  | false =>
      mixedWord (FreeGroup.of (false, false)) (FreeGroup.of (true, false))
        (FreeGroup.of (false, true)) (FreeGroup.of (true, true))
  | true => FreeGroup.of (false, true) * FreeGroup.of (true, true)

lemma counterexample_coH : CoH counterexample := by
  intro i
  cases i <;> constructor <;> simp [counterexample, mixedWord, sub]

open DihedralGroup (r sr)

def dihedralLift (n : ℕ) : Word Bool →* DihedralGroup n :=
  FreeGroup.lift (fun i : Bool => if i then sr 0 else r 1)

lemma left_obstruction :
    ∀ x : DihedralGroup 3, mixedWord x (r 1) (sr 0) (sr 0) ≠ 1 := by
  first
  | decide
  | intro x
    cases x with
    | r i => fin_cases i <;> decide
    | sr i => fin_cases i <;> decide

lemma right_obstruction :
    ∀ x : DihedralGroup 5, mixedWord (r 1) x (sr 0) (sr 0) ≠ 1 := by
  first
  | decide
  | intro x
    cases x with
    | r i => fin_cases i <;> decide
    | sr i => fin_cases i <;> decide

lemma counterexample_no_left : ¬ LeftInv counterexample := by
  rintro ⟨f, hf⟩
  let p := dihedralLift 3
  have htrue : p (f true) * sr 0 = 1 := by
    simpa [p, dihedralLift, counterexample, sub] using
      congrArg (fun w : Word Bool => p w) (hf true)
  have hreflection : p (f true) = sr 0 := by
    calc
      p (f true) = (p (f true) * sr 0) * sr 0 := by
        rw [mul_assoc, DihedralGroup.sr_mul_self, mul_one]
      _ = sr 0 := by rw [htrue, one_mul]
  have hfalse : mixedWord (p (f false)) (r 1) (p (f true)) (sr 0) = 1 := by
    simpa [p, dihedralLift, counterexample, mixedWord, sub] using
      congrArg (fun w : Word Bool => p w) (hf false)
  rw [hreflection] at hfalse
  exact left_obstruction (p (f false)) hfalse

lemma counterexample_no_right : ¬ RightInv counterexample := by
  rintro ⟨f, hf⟩
  let p := dihedralLift 5
  have htrue : sr 0 * p (f true) = 1 := by
    simpa [p, dihedralLift, counterexample, sub] using
      congrArg (fun w : Word Bool => p w) (hf true)
  have hreflection : p (f true) = sr 0 := by
    calc
      p (f true) = sr 0 * (sr 0 * p (f true)) := by
        rw [← mul_assoc, DihedralGroup.sr_mul_self, one_mul]
      _ = sr 0 := by rw [htrue, mul_one]
  have hfalse : mixedWord (r 1) (p (f false)) (sr 0) (p (f true)) = 1 := by
    simpa [p, dihedralLift, counterexample, mixedWord, sub] using
      congrArg (fun w : Word Bool => p w) (hf false)
  rw [hreflection] at hfalse
  exact right_obstruction (p (f false)) hfalse

end OMA.Mo51393

theorem OMA.solution : type_of% @OMA.S_mo_51393.main := by
  exact ⟨OMA.Mo51393.circle_inverses,
    ⟨OMA.Mo51393.counterexample, OMA.Mo51393.counterexample_coH,
      OMA.Mo51393.counterexample_no_left, OMA.Mo51393.counterexample_no_right⟩⟩
