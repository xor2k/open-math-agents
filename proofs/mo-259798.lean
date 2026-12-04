import OMAStatements.S_mo_259798

open OMA.S_mo_259798
open scoped Matrix ComplexOrder

namespace OMA

private def mo259798Entry : A →ₗ[ℂ] ℂ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma mo259798CP : CompletelyPositive mo259798Entry := by
  intro n X
  let B : Matrix (Fin n × Fin 2) (Fin n) ℂ := fun ki j => X ki.1 j ki.2 0
  have h : ((star X * X).map mo259798Entry) = Bᴴ * B := by
    ext i j
    change mo259798Entry ((star X * X) i j) = (Bᴴ * B) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    change ((star X) i k * X k j) 0 0 = _
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply] <;> rfl
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self B

private noncomputable def mo259798Half : Projection :=
  ⟨!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2], by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.star_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def mo259798First : Projection :=
  ⟨!![(1 : ℂ), 0; 0, 0], by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.star_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def mo259798Second : Projection :=
  ⟨!![(0 : ℂ), 0; 0, 1], by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.star_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma mo259798Equivalent :
    ∃ v : A, star v * v = mo259798First.val ∧ v * star v = mo259798Second.val := by
  refine ⟨!![(0 : ℂ), 0; 1, 0], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mo259798First, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mo259798Second, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_259798.main := by
  refine ⟨OMA.mo259798Entry, ?_, OMA.mo259798CP, ?_, ?_⟩
  · change (1 : A) 0 0 = 1
    simp
  · refine ⟨OMA.mo259798Half, ?_⟩
    change (1 / 2 : ℂ) * (1 / 2) ≠ 1 / 2
    norm_num
  · rintro ⟨rankImage, hEq, hZero, hOne⟩
    have h := hEq OMA.mo259798First OMA.mo259798Second OMA.mo259798Equivalent
    rw [hOne OMA.mo259798First (by rfl), hZero OMA.mo259798Second (by rfl)] at h
    norm_num at h
