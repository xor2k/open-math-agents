import OMAStatements.S_mo_376719
import Mathlib

open OMA.S_mo_376719

lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := fun
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, hi⟩ => by omega

lemma bracket_E_F : bracket E F = H := by
  ext i j
  revert i j
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
    simp [bracket, E, F, H, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

lemma eta_H : eta H = 1 := by
  simp [eta, H] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  refine ⟨bracket_E_F, ?_, ?_, eta_H, ?_, ?_, ?_⟩
  · simp [eta, E] <;> norm_num
  · simp [eta, F] <;> norm_num
  · rw [bracket_E_F, eta_H]
  · simp [eta, bracket, H, E, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [eta, bracket, H, F, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
