import OMAStatements.S_mo_361190

open OMA.S_mo_361190
open scoped Matrix

@[local simp] lemma vecCons_fin_three_two {α : Type*} (a : α) (v : Fin 2 → α) :
    Matrix.vecCons a v (2 : Fin 3) = v 1 := rfl

lemma upper_g : Upper g := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [g]

lemma upper_h : Upper h := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [h]

lemma inv_g : Inv g := by
  refine ⟨!![1, -1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [g, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

lemma inv_h : Inv h := by
  refine ⟨!![1, 0, -1; 0, 1, 0; 0, 0, 1], ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [h, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

lemma inv_s : Inv s := by
  refine ⟨s, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [s, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem OMA.solution : type_of% @OMA.S_mo_361190.main := by
  refine ⟨upper_g, inv_g, upper_h, inv_h, ?_, inv_s, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [g, h]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [s, g, h, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro ⟨X, hX, ⟨B, _, hBX⟩, hconj⟩
    have h10 : X 1 0 = 0 := hX 1 0 (by decide)
    have h20 : X 2 0 = 0 := hX 2 0 (by decide)
    have h21 : X 2 1 = 0 := hX 2 1 (by decide)
    have he := congrArg (fun A : M => A 0 1) hconj
    have h00 : X 0 0 = 0 := by
      simpa [g, h, Matrix.mul_apply, Fin.sum_univ_three, h21] using he
    have hb := congrArg (fun A : M => A 0 0) hBX
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h00, h10, h20] at hb
