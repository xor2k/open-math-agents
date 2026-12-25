import OMAStatements.S_mo_146099

open OMA.S_mo_146099

namespace OMA.S_mo_146099

private lemma sl_inv_coe {R : Type*} [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    ((M⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) R) := rfl

private lemma det_eq_one {R : Type*} [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  have hd := M.2
  rw [Matrix.det_fin_two] at hd
  exact hd

private lemma slTrace_fundamental {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * B) + slTrace (A * B⁻¹) = slTrace A * slTrace B := by
  simp [slTrace, Matrix.SpecialLinearGroup.coe_mul, sl_inv_coe,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

private lemma slTrace_mul_comm {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * B) = slTrace (B * A) := by
  simp only [slTrace, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma slTrace_inv {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace A⁻¹ = slTrace A := by
  simp [slTrace, sl_inv_coe, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  ring

private lemma slTrace_one {R : Type*} [CommRing R] :
    slTrace (1 : Matrix.SpecialLinearGroup (Fin 2) R) = 2 := by
  simp only [slTrace, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_fin_two,
    Matrix.one_apply_eq]
  ring

private lemma slTrace_sq {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * A) = slTrace A ^ 2 - 2 := by
  have h := slTrace_fundamental A A
  rw [mul_inv_cancel, slTrace_one] at h
  linear_combination h

private lemma slTrace_commutator {R : Type*} [CommRing R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * B * A⁻¹ * B⁻¹) =
      slTrace A ^ 2 + slTrace B ^ 2 + slTrace (A * B) ^ 2 -
        slTrace A * slTrace B * slTrace (A * B) - 2 := by
  have h1 := slTrace_fundamental (A * B) (B * A)
  have h1_rhs : slTrace (B * A) = slTrace (A * B) := slTrace_mul_comm B A
  have h1_inv : (A * B) * (B * A)⁻¹ = A * B * A⁻¹ * B⁻¹ := by group
  have h2 := slTrace_fundamental (A * B * B) A
  have h2_inv : (A * B * B) * A⁻¹ = A * (B * B) * A⁻¹ := by group
  have h2_tr : slTrace (A * (B * B) * A⁻¹) = slTrace (B * B) := by
    rw [slTrace_mul_comm (A * (B * B)) A⁻¹]; simp only [inv_mul_cancel_left]
  have h2_lhs : slTrace (A * B * B * A) = slTrace (A * B * (B * A)) := by congr 1; group
  have h3 := slTrace_fundamental (A * B) B
  have h3_inv : slTrace (A * B * B⁻¹) = slTrace A := by simp only [mul_inv_cancel_right]
  rw [h1_rhs, h1_inv] at h1
  rw [h2_inv, h2_tr, slTrace_sq B, h2_lhs] at h2
  rw [h3_inv] at h3
  have h_abb : slTrace (A * B * B) = slTrace (A * B) * slTrace B - slTrace A := by
    linear_combination h3
  linear_combination h1 - h2 - slTrace A * h_abb

private lemma fricke_sum {R : Type*} [CommRing R]
    (A B C : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * B * C) + slTrace (A * C * B) =
      slTrace A * slTrace (B * C) + slTrace B * slTrace (C * A) +
        slTrace C * slTrace (A * B) - slTrace A * slTrace B * slTrace C := by
  have h1 := slTrace_fundamental A (B * C)
  have h2 := slTrace_fundamental (A * C⁻¹) B⁻¹
  have h3 := slTrace_fundamental A C
  have h4 := slTrace_fundamental (B * A) C⁻¹
  have h1_inv : A * (B * C)⁻¹ = A * C⁻¹ * B⁻¹ := by group
  have h2_inv : (A * C⁻¹) * B⁻¹⁻¹ = A * C⁻¹ * B := by group
  have h2_tr : slTrace (A * C⁻¹ * B) = slTrace (B * A * C⁻¹) := by
    rw [slTrace_mul_comm (A * C⁻¹) B]; congr 1; group
  have h4_inv : (B * A) * C⁻¹⁻¹ = B * A * C := by group
  have h4_tr : slTrace (B * A * C) = slTrace (A * C * B) := by
    rw [slTrace_mul_comm (B * A) C, show C * (B * A) = (C * B) * A by group,
      slTrace_mul_comm (C * B) A]
    congr 1; group
  have h4_ba : slTrace (B * A) = slTrace (A * B) := slTrace_mul_comm B A
  have h3_c : slTrace C⁻¹ = slTrace C := slTrace_inv C
  have h2_b : slTrace B⁻¹ = slTrace B := slTrace_inv B
  rw [h1_inv, ← mul_assoc] at h1
  rw [h2_inv, h2_tr, h2_b] at h2
  rw [h4_inv, h4_tr, h4_ba, h3_c] at h4
  have h_ac_inv : slTrace (A * C⁻¹) = slTrace A * slTrace C - slTrace (C * A) := by
    rw [slTrace_mul_comm C A]
    linear_combination h3
  linear_combination h1 - h2 + h4 - slTrace B * h_ac_inv

private lemma fricke_prod {R : Type*} [CommRing R]
    (A B C : Matrix.SpecialLinearGroup (Fin 2) R) :
    slTrace (A * B * C) * slTrace (A * C * B) =
      slTrace A ^ 2 + slTrace B ^ 2 + slTrace C ^ 2 +
        slTrace (A * B) ^ 2 + slTrace (B * C) ^ 2 + slTrace (C * A) ^ 2 -
        slTrace A * slTrace B * slTrace (A * B) -
        slTrace B * slTrace C * slTrace (B * C) -
        slTrace C * slTrace A * slTrace (C * A) +
        slTrace (A * B) * slTrace (B * C) * slTrace (C * A) - 4 := by
  have h1 := slTrace_fundamental (A * B * C) (A * C * B)
  have h1_inv : slTrace ((A * B * C) * (A * C * B)⁻¹) = slTrace (B * C * B⁻¹ * C⁻¹) := by
    have : (A * B * C) * (A * C * B)⁻¹ = A * (B * C * B⁻¹ * C⁻¹) * A⁻¹ := by group
    rw [this, slTrace_mul_comm (A * (B * C * B⁻¹ * C⁻¹)) A⁻¹]
    simp only [inv_mul_cancel_left]
  have h_comm_bc := slTrace_commutator B C
  have h2 := slTrace_fundamental (C * B * A * B) (C * A)
  have h2_lhs : slTrace (C * B * A * B * (C * A)) = slTrace (A * B * C * (A * C * B)) := by
    rw [show C * B * A * B * (C * A) = (C * B) * (A * B * C * A) by group,
      slTrace_mul_comm (C * B) (A * B * C * A)]
    congr 1; group
  have h2_inv : slTrace (C * B * A * B * (C * A)⁻¹) = slTrace (A * B * A⁻¹ * B) := by
    rw [show C * B * A * B * (C * A)⁻¹ = C * (B * A * B * A⁻¹) * C⁻¹ by group,
      slTrace_mul_comm (C * (B * A * B * A⁻¹)) C⁻¹]
    simp only [inv_mul_cancel_left]
    rw [show B * A * B * A⁻¹ = B * (A * B * A⁻¹) by group,
      slTrace_mul_comm B (A * B * A⁻¹)]
  have h3 := slTrace_fundamental (A * B) (C * B)
  have h3_lhs : slTrace (A * B * (C * B)) = slTrace (C * B * A * B) := by
    rw [slTrace_mul_comm (A * B) (C * B)]; congr 1; group
  have h3_inv : slTrace (A * B * (C * B)⁻¹) = slTrace (A * C⁻¹) := by
    congr 1; group
  have h3_cb : slTrace (C * B) = slTrace (B * C) := slTrace_mul_comm C B
  have h4 := slTrace_fundamental A C
  have h4_ac : slTrace (A * C) = slTrace (C * A) := slTrace_mul_comm A C
  have h5 := slTrace_fundamental (A * B) (A⁻¹ * B)
  have h5_inv : slTrace (A * B * (A⁻¹ * B)⁻¹) = slTrace (A * A) := by
    rw [show A * B * (A⁻¹ * B)⁻¹ = A * A by group]
  have h5_lhs : slTrace (A * B * (A⁻¹ * B)) = slTrace (A * B * A⁻¹ * B) := by
    congr 1; group
  have h6 := slTrace_fundamental B A⁻¹
  have h6_inv : slTrace (B * A⁻¹⁻¹) = slTrace (A * B) := by
    rw [show B * A⁻¹⁻¹ = B * A by group, slTrace_mul_comm B A]
  have h6_ai : slTrace A⁻¹ = slTrace A := slTrace_inv A
  have h6_bai : slTrace (B * A⁻¹) = slTrace (A⁻¹ * B) := slTrace_mul_comm B A⁻¹
  rw [h1_inv, h_comm_bc] at h1
  rw [h2_lhs, h2_inv] at h2
  rw [h3_lhs, h3_inv, h3_cb] at h3
  rw [h4_ac] at h4
  rw [h5_inv, slTrace_sq A, h5_lhs] at h5
  rw [h6_inv, h6_ai, h6_bai] at h6
  linear_combination -h1 + h2 + slTrace (C * A) * h3 - slTrace (C * A) * h4 - h5 -
    slTrace (A * B) * h6

end OMA.S_mo_146099

theorem OMA.solution : type_of% @OMA.S_mo_146099.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A B; exact OMA.S_mo_146099.slTrace_fundamental A B
  · intro R _ A B; exact OMA.S_mo_146099.slTrace_commutator A B
  · intro R _ A B C D hABCD a b c d x y z
    have hD : D = (A * B * C)⁻¹ := eq_inv_of_mul_eq_one_right hABCD
    have hd_eq : d = slTrace (A * B * C) := by
      change slTrace D = _
      rw [hD, OMA.S_mo_146099.slTrace_inv]
    have hs := OMA.S_mo_146099.fricke_sum A B C
    have hp := OMA.S_mo_146099.fricke_prod A B C
    have hsum : d + slTrace (A * C * B) = a * y + b * z + c * x - a * b * c := by
      simpa [a, b, c, x, y, z, hd_eq] using hs
    have hprod : d * slTrace (A * C * B) =
        a ^ 2 + b ^ 2 + c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 -
        a * b * x - b * c * y - c * a * z + x * y * z - 4 := by
      simpa [a, b, c, x, y, z, hd_eq] using hp
    linear_combination d * hsum - hprod
