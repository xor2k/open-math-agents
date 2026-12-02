import OMAStatements.S_mo_268475
import Mathlib

open OMA.S_mo_268475 in
theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (fun _ => 1)
    simp at this
  · intro g f f' h
    have h11 := h ![1, 1]
    have h10 := h ![1, 0]
    have h01 := h ![0, 1]
    have hdet := g.2
    set M : Matrix (Fin 2) (Fin 2) k := (g : Matrix (Fin 2) (Fin 2) k)
    rw [Matrix.det_fin_two] at hdet
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    simp only [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h11 h10 h01
    simp only [LinearMap.coe_proj, Function.eval]
    linear_combination h11 - h10 - h01 + (f 1) * hdet + (f 0 * (M 0 0 * M 1 0) + M 1 0 * f 1 * M 0 1 + f 2 * (M 0 1 * M 1 1)) * h2
