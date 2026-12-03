import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163

set_option maxHeartbeats 800000 in
lemma hyper_act1 (g : Mat) (a : Tensor) :
    hyper (act1 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act1, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 800000 in
lemma hyper_act2 (g : Mat) (a : Tensor) :
    hyper (act2 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act2, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

set_option maxHeartbeats 800000 in
lemma hyper_act3 (g : Mat) (a : Tensor) :
    hyper (act3 g a) = (Matrix.det g) ^ 2 * hyper a := by
  simp only [hyper, act3, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

def zeroTensor : Tensor := fun _ _ _ => 0

def ghzTensor : Tensor := fun i j k =>
  (Nat.cast (Fin.val i) : ℂ) * (Nat.cast (Fin.val j) : ℂ) * (Nat.cast (Fin.val k) : ℂ) +
  (1 - (Nat.cast (Fin.val i) : ℂ)) * (1 - (Nat.cast (Fin.val j) : ℂ)) *
    (1 - (Nat.cast (Fin.val k) : ℂ))

lemma hyper_nonconst : ∃ a b : Tensor, hyper a ≠ hyper b := by
  have h0 : Fin.val (0 : Fin 2) = 0 := rfl
  have h1 : Fin.val (1 : Fin 2) = 1 := rfl
  have ha : hyper zeroTensor = 0 := by
    simp only [hyper, zeroTensor]
    ring
  have hb : hyper ghzTensor = 1 := by
    simp only [hyper, ghzTensor, h0, h1, Nat.cast_zero, Nat.cast_one]
    ring
  refine ⟨zeroTensor, ghzTensor, ?_⟩
  rw [ha, hb]
  exact zero_ne_one

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ⟨?_, ?_, ?_⟩, hyper_nonconst⟩
  · rw [hyper_act1, hg]
    ring
  · rw [hyper_act2, hg]
    ring
  · rw [hyper_act3, hg]
    ring
