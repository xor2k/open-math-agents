import OMAStatements.S_mo_160482
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_160482

def T (s4 : Bool) : MatrixModel := ⟨F, F.atom, F.neg, F.arr, F.box, F.univ, Der s4⟩

theorem valT (s4 : Bool) (p : F) : val (T s4) p = p := by
  induction p <;> simp_all [val, T]

def S (s4 : Bool) : Setoid F where
  r a b := ∀ c, Der s4 (run (T s4) c a) ↔ Der s4 (run (T s4) c b)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

def Q (s4 : Bool) : MatrixModel where
  A := Quotient (S s4)
  pred k l := Quotient.mk _ (F.atom k l)
  N := Quotient.map F.neg (fun _ _ h c => h (Frame.n :: c))
  I := Quotient.map₂ F.arr (fun a a' h b b' h' c => by
    have h1 := h (Frame.left b :: c)
    have h2 := h' (Frame.right a' :: c)
    simp only [run, act, valT] at h1 h2
    exact h1.trans h2)
  B := Quotient.map F.box (fun _ _ h c => h (Frame.b :: c))
  U x := Quotient.map (F.univ x) (fun _ _ h c => h (Frame.u x :: c))
  D := Quotient.lift (Der s4) (fun _ _ h => propext (h []))

theorem valQ (s4 : Bool) (p : F) : val (Q s4) p = Quotient.mk (S s4) p := by
  induction p <;> simp only [val, *] <;> rfl

theorem actQ (s4 : Bool) (a : F) (f : Frame) :
    act (Q s4) (Quotient.mk (S s4) a) f = Quotient.mk (S s4) (act (T s4) a f) := by
  cases f <;> simp only [act, valQ, valT] <;> rfl

theorem runQ (s4 : Bool) (c : List Frame) (a : F) :
    run (Q s4) c (Quotient.mk (S s4) a) = Quotient.mk (S s4) (run (T s4) c a) := by
  induction c generalizing a with
  | nil => rfl
  | cons f c ih =>
    show run (Q s4) c (act (Q s4) (Quotient.mk (S s4) a) f) = _
    rw [actQ]
    exact ih _

end OMA_Helpers

open OMA_Helpers OMA.S_mo_160482 in
theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro hd M hadm _
    induction hd with
    | ax h => exact hadm.1 _ h
    | mp _ _ ih1 ih2 => exact hadm.2.1 _ _ ih1 ih2
    | nec _ ih => exact hadm.2.2.1 _ ih
    | gen x _ ih => exact hadm.2.2.2 x _ ih
  · intro h
    have adm : admissible s4 (Q s4) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [valQ]
        exact Der.ax hp
      · intro a b
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        intro h1 h2
        exact Der.mp h1 h2
      · intro a
        induction a using Quotient.inductionOn
        intro h1
        exact Der.nec h1
      · intro x a
        induction a using Quotient.inductionOn
        intro h1
        exact Der.gen x h1
    have red : reduced (Q s4) := by
      intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro hab
      apply Quotient.sound
      intro c
      have := hab c
      rw [runQ, runQ] at this
      exact this
    have := h (Q s4) adm red
    rw [valQ] at this
    exact this
