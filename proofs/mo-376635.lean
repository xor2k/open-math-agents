import OMAStatements.S_mo_376635
import Mathlib

open OMA.S_mo_376635

namespace Plumbing

set_option maxHeartbeats 4000000 in
lemma rightInv : matMul e8Mat e8Inv = matId 8 := by
  funext i j
  revert i j
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma leftInv : matMul e8Inv e8Mat = matId 8 := by
  funext i j
  revert i j
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma signs : matMul (matMul (matTranspose e8SignDiag) e8Mat) e8SignDiag = e8MatPlus := by
  funext i j
  revert i j
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma expand8 (f : Fin 8 → ℤ) :
    intFinSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  change 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 = _
  rw [zero_add]

set_option maxHeartbeats 4000000 in
lemma compose (A B : Fin 8 → Fin 8 → ℤ) (v : Fin 8 → ℤ) :
    matVec A (matVec B v) = matVec (matMul A B) v := by
  funext i
  simp only [matVec, matMul, expand8]
  ring

set_option maxHeartbeats 4000000 in
lemma identity (v : Fin 8 → ℤ) : matVec (matId 8) v = v := by
  funext i
  fin_cases i <;> norm_num [matVec, expand8, matId, Fin.val_zero, Fin.val_one] <;> rfl

set_option maxHeartbeats 4000000 in
lemma evenQ (v : Fin 8 → ℤ) : ∃ k : ℤ, quadForm e8Mat v = 2 * k := by
  refine ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 +
    v 6 ^ 2 + v 7 ^ 2 - v 0 * v 1 - v 1 * v 2 - v 2 * v 3 - v 3 * v 4 -
    v 4 * v 5 - v 5 * v 6 - v 4 * v 7, ?_⟩
  simp +decide [quadForm, matVec, expand8, e8Mat, e8Adj]
  ring!

set_option maxHeartbeats 4000000 in
lemma scaled (v : Fin 8 → ℤ) : 840 * quadForm e8Mat v = e8ScaledSOS v := by
  simp +decide [quadForm, matVec, expand8, e8Mat, e8Adj, e8ScaledSOS]
  ring!

set_option maxHeartbeats 4000000 in
lemma diag (P : Fin 8 → Fin 8 → ℤ) :
    matMul (matMul (matTranspose P) e8Mat) P 0 0 =
      quadForm e8Mat (fun i => P i 0) := by
  simp only [matMul, matTranspose, quadForm, matVec, expand8]
  ring!

lemma nonnegQ (v : Fin 8 → ℤ) : 0 ≤ quadForm e8Mat v := by
  have h := scaled v
  have hs : 0 ≤ e8ScaledSOS v := by
    simp only [e8ScaledSOS, mul_assoc, ← sq]
    positivity
  omega

set_option maxHeartbeats 4000000 in
lemma zeroQ (v : Fin 8 → ℤ) : quadForm e8Mat v = 0 ↔ v = fun _ => 0 := by
  constructor
  · intro h
    have hs := (scaled v).symm
    rw [h, mul_zero] at hs
    simp only [e8ScaledSOS, mul_assoc, ← sq] at hs
    repeat
      rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hs
    norm_num [sq_eq_zero_iff] at hs
    rcases hs with ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
    funext i
    fin_cases i <;> simp only <;> first | omega | (norm_num; omega)
  · rintro rfl
    simp [quadForm, expand8]

lemma trivialImage {A : Type} (G : AbelianGroupData A) (a b c : A)
    (h : IsPoincareAbelianImage G a b c) :
    a = G.one ∧ b = G.one ∧ c = G.one := by
  let : Zero A := ⟨G.one⟩
  let : Add A := ⟨G.mul⟩
  let : Neg A := ⟨G.inv⟩
  let : AddCommGroup A := {
    zero := G.one
    add := G.mul
    neg := G.inv
    add_assoc := G.mul_assoc
    zero_add := G.one_mul
    add_zero := G.mul_one
    neg_add_cancel := G.mul_left_inv
    add_comm := G.mul_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }
  obtain ⟨ha, hb, hc⟩ := h
  change 0 + a + a = a + b + c at ha
  change 0 + b + b + b = a + b + c at hb
  change 0 + c + c + c + c + c = a + b + c at hc
  have ea : a = b + c := by
    rw [zero_add, add_assoc] at ha
    exact add_left_cancel ha
  subst a
  have eb : b = c + c := by
    apply add_left_cancel (a := b + b)
    calc
      _ = 0 + b + b + b := by abel
      _ = _ := hb
      _ = _ := by abel
  subst b
  have ec : c = 0 := by
    apply add_left_cancel (a := c + c + c + c + c)
    calc
      _ = (c + c + c) + (c + c) + c := by abel
      _ = _ := hc.symm
      _ = _ := by abel
  change _ = (0 : A) ∧ _ = (0 : A) ∧ c = 0
  simp [ec]

end Plumbing

open Plumbing

theorem OMA.solution : type_of% @OMA.S_mo_376635.main := by
  refine ⟨⟨?_, rightInv, leftInv, ?_, ?_, signs⟩,
    ⟨evenQ, scaled, nonnegQ, zeroQ, ?_, ?_, by decide⟩,
    ⟨@trivialImage, ?_⟩⟩
  · funext i j
    revert i j
    decide +kernel
  · intro w
    exact ⟨matVec e8Inv w, by rw [compose, rightInv, identity]⟩
  · intro v w h
    have e := congrArg (matVec e8Inv) h
    rwa [compose, compose, leftInv, identity, identity] at e
  · intro v hv
    have hn := mt (zeroQ v).mp hv
    have hp := nonnegQ v
    obtain ⟨k, hk⟩ := evenQ v
    omega
  · rintro ⟨P, h⟩
    obtain ⟨k, hk⟩ := evenQ (fun i => P i 0)
    rw [← diag P, h] at hk
    change (1 : ℤ) = 2 * k at hk
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
    · exact fun h => (by decide : a5GenA 0 ≠ id 0) (congrFun h 0)
    · exact fun h => (by decide : a5GenB 0 ≠ id 0) (congrFun h 0)
    · exact fun h => (by decide : a5GenC 0 ≠ id 0) (congrFun h 0)
