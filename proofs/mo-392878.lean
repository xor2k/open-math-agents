import OMAStatements.S_mo_392878
import Mathlib

namespace H392878
open Quaternion

theorem no_two (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let bs : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := A, j := B, k := A * B
      i_mul_i := by rw [hA]; simp
      j_mul_j := by rw [hB]; simp
      i_mul_j := rfl
      j_mul_i := by simp; exact eq_neg_of_add_eq_zero_right hAB }
  let ψ : ℍ[ℚ] →ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] _).toAlgHom.comp bs.liftHom
  let _ : Module ℍ[ℚ] (Fin 6 → ℚ) := Module.compHom (Fin 6 → ℚ) ψ.toRingHom
  have : IsScalarTower ℚ ℍ[ℚ] (Fin 6 → ℚ) := by
    constructor
    intro q h v
    show ψ (q • h) v = q • ψ h v
    rw [map_smul]; rfl
  have h1 := Module.finrank_mul_finrank ℚ ℍ[ℚ] (Fin 6 → ℚ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h1
  omega


def J : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0]

end H392878

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨⟨fun _ => H392878.J, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H392878.J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · intro i
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H392878.J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨A, -, h2, h3⟩
    by_contra hm
    push Not at hm
    exact H392878.no_two (A ⟨0, by omega⟩) (A ⟨1, hm⟩) (h2 _) (h2 _)
      (h3 _ _ (by simp [Fin.ext_iff]))
