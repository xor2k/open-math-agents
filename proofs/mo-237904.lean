import OMAStatements.S_mo_237904
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_237904
open scoped Kronecker

theorem tensor (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Fin 3 → Matrix ι ι ℂ) (DA : Fin 3 → Fin 3 → Matrix ι ι ℂ)
      (B : Fin 3 → Matrix κ κ ℂ) (DB : Fin 3 → Fin 3 → Matrix κ κ ℂ)
      (hA : ∀ i, (A i).trace = 0) (hDA : ∀ i j, (DA i j).trace = 0)
      (hB : ∀ i, (B i).trace = 0) (hDB : ∀ i j, (DB i j).trace = 0) :
      cs (fun i => A i ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B i)
          (fun i j => DA i j ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ DB i j)
        = (Fintype.card κ : ℂ) * cs A DA + (Fintype.card ι : ℂ) * cs B DB := by
  unfold cs
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one, hA, hB, hDA, hDB]
  ring

theorem spin_eq (w : Fin 3 → ℂ) : conn spinGen w =
    !![-Complex.I / 2 * w 2, -Complex.I / 2 * w 0 - w 1 / 2;
       -Complex.I / 2 * w 0 + w 1 / 2, Complex.I / 2 * w 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conn, spinGen] <;> ring

theorem vec_eq (w : Fin 3 → ℂ) : conn vecGen w =
    !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conn, vecGen]

theorem spin_tr (w : Fin 3 → ℂ) : (conn spinGen w).trace = 0 := by
  rw [spin_eq]; simp [Matrix.trace_fin_two]; ring

theorem vec_tr (w : Fin 3 → ℂ) : (conn vecGen w).trace = 0 := by
  rw [vec_eq]; simp [Matrix.trace_fin_three]

theorem spin2 (u v : Fin 3 → ℂ) : (conn spinGen u * conn spinGen v).trace =
    -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / 2 := by
  rw [spin_eq, spin_eq]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem vec2 (u v : Fin 3 → ℂ) : (conn vecGen u * conn vecGen v).trace =
    -2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
  rw [vec_eq, vec_eq]
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem spin3 (u v w : Fin 3 → ℂ) :
    (conn spinGen u * conn spinGen v * conn spinGen w).trace =
    -(u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
      + u 2 * (v 0 * w 1 - v 1 * w 0)) / 4 := by
  rw [spin_eq, spin_eq, spin_eq]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three]
  ring

theorem vec3 (u v w : Fin 3 → ℂ) :
    (conn vecGen u * conn vecGen v * conn vecGen w).trace =
    -(u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
      + u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  rw [vec_eq, vec_eq, vec_eq]
  simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem four (w : Fin 3 → Fin 3 → ℂ) (dw : Fin 3 → Fin 3 → Fin 3 → ℂ) :
      cs (fun i => conn vecGen (w i)) (fun i j => conn vecGen (dw i j))
        = 4 * cs (fun i => conn spinGen (w i)) (fun i j => conn spinGen (dw i j)) := by
  unfold cs
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [spin2, spin3, vec2, vec3]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_237904.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ _ _ _ _ A DA B DB hA hDA hB hDB
    exact OMA_Helpers.tensor ι κ A DA B DB hA hDA hB hDB
  · intro w dw
    refine ⟨OMA_Helpers.four w dw, ?_⟩
    have h := OMA_Helpers.tensor (Fin 2) (Fin 3) _ _ _ _
      (fun i => OMA_Helpers.spin_tr (w i)) (fun i j => OMA_Helpers.spin_tr (dw i j))
      (fun i => OMA_Helpers.vec_tr (w i)) (fun i j => OMA_Helpers.vec_tr (dw i j))
    refine h.trans ?_
    rw [OMA_Helpers.four w dw]
    simp only [Fintype.card_fin]
    push_cast
    ring
  · intro p k
    ring
