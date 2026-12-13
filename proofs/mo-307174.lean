import OMAStatements.S_mo_307174
import Mathlib

namespace OMA.Mo307174Aux

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private def g : M := Matrix.of fun i j => if i.val = j.val ∨ (i.val = 0 ∧ j.val = 1) then 1 else 0
private def u : M := Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then -1 else if i.val = j.val then 1 else 0
private def A : M := Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 then 1 else 0
private def B : M := Matrix.of fun i j => if i.val = 1 ∧ j.val = 2 then 1 else 0
private def C : M := Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 then -1 else B i j

private theorem val_two : (2 : Fin 3).val = 2 := rfl

private theorem det_g : g.det = 1 := by
  norm_num [val_two, g, Matrix.det_fin_three]

private theorem upper_g (i j : Fin 3) (h : j < i) : g i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [val_two, g, Fin.lt_def] at *

private theorem strict_A (i j : Fin 3) (h : j ≤ i) : A i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [val_two, A, Fin.le_def] at *

private theorem strict_B (i j : Fin 3) (h : j ≤ i) : B i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [val_two, B, Fin.le_def] at *

private theorem gu : g * u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [val_two, g, u, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> decide

private theorem ug : u * g = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [val_two, g, u, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> decide

private theorem conj_A : u * A * g = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [val_two, g, u, A, Matrix.mul_apply, Fin.sum_univ_three] <;> decide

private theorem conj_B : u * B * g = C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [val_two, g, u, B, C, Matrix.mul_apply, Fin.sum_univ_three] <;> decide

private theorem add_CA : C + A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [val_two, A, B, C]

end OMA.Mo307174Aux

open OMA.Mo307174Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307174.main) := by
  rintro ⟨n, Q, _, hadd, _, hinv, hspan⟩
  have vanish (k : Fin n) : Q k A A = 0 := by
    by_contra hne
    obtain ⟨lam, h⟩ := hinv k g u det_g upper_g gu ug
    have hfix := h A A strict_A strict_A
    rw [conj_A] at hfix
    have hlam : lam = 1 := by
      apply mul_right_cancel₀ hne
      simpa using hfix.symm
    have hmix := h B A strict_B strict_A
    rw [conj_B, conj_A, hlam, one_mul] at hmix
    have hsum := hadd k C A A
    rw [add_CA, hmix] at hsum
    exact hne (by linear_combination -hsum)
  let R : M → M → ℂ := fun X Y => X 0 2 * Y 0 2
  obtain ⟨c, hc⟩ := hspan R
    (by intro X Y; exact mul_comm _ _)
    (by intro X Y Z; simp [R, add_mul])
    (by intro c X Y; simp [R, mul_assoc])
  have heval := hc A A strict_A strict_A
  simp only [vanish, mul_zero, Finset.sum_const_zero] at heval
  norm_num [val_two, R, A] at heval
