import OMAStatements.S_mo_258751

open OMA.S_mo_258751

namespace OMA.Mo258751

lemma complex_identity_entry :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
  simp

lemma square_A_matrix :
    ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Complex.I_mul_I]

lemma square_A_involution : (A * A : SU2) * (A * A) = 1 := by
  apply Subtype.ext
  change (((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
    ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  rw [square_A_matrix]
  simp

lemma square_A_ne_one : (A * A : SU2) ≠ 1 := by
  intro h
  have hm := congrArg (fun z : SU2 => (z : Matrix (Fin 2) (Fin 2) ℂ)) h
  change ((A * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 at hm
  rw [square_A_matrix] at hm
  have he := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℂ => z 0 0) hm
  change -(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at he
  simp only [complex_identity_entry] at he
  norm_num at he

def signValue : QuaternionGroup 2 → SU2
  | QuaternionGroup.a _ => 1
  | QuaternionGroup.xa _ => A * A

def signHom : QuaternionGroup 2 →* SU2 where
  toFun := signValue
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b)
    · change (1 : SU2) = 1 * 1
      simp
    · change (A * A : SU2) = 1 * (A * A)
      simp
    · change (A * A : SU2) = (A * A) * 1
      simp
    · change (1 : SU2) = (A * A) * (A * A)
      exact square_A_involution.symm

lemma exists_conjugator : ∃ B : SU2, B * A = X * B := by
  let r : ℝ := Real.sqrt (1 / 2)
  let z : ℂ := (r : ℂ)
  have hr : r * r = 1 / 2 := by
    simpa [r, pow_two] using Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hz : (starRingEnd ℂ) z = z := by simp [z]
  have hsq : z * z = 1 / 2 := by
    change (r : ℂ) * (r : ℂ) = 1 / 2
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hr
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  let B : SU2 :=
    ⟨!![z, Complex.I * z; Complex.I * z, z], by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hz]
        · linear_combination 2 * hsq - z ^ 2 * hi
        · ring
        · ring
        · linear_combination 2 * hsq - z ^ 2 * hi
      · simp [Matrix.det_fin_two]
        linear_combination 2 * hsq - z ^ 2 * hi⟩
  refine ⟨B, Subtype.ext ?_⟩
  change (B : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) =
    (X : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, A, X, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -z * hi
  · linear_combination z * hi
  · ring

end OMA.Mo258751

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro h
  obtain ⟨φ, _, hφ⟩ := h OMA.Mo258751.signHom
  have ha := hφ (QuaternionGroup.a 1)
  have hx := hφ (QuaternionGroup.xa 0)
  change (1 : SU2) = φ (A ^ 1) at ha
  change (A * A : SU2) = φ (X * A ^ 0) at hx
  simp only [pow_one] at ha
  simp only [pow_zero, mul_one] at hx
  obtain ⟨B, hB⟩ := OMA.Mo258751.exists_conjugator
  have hc := congrArg φ hB
  simp only [map_mul, ← ha, ← hx, mul_one] at hc
  exact OMA.Mo258751.square_A_ne_one (mul_right_cancel (hc.symm.trans (one_mul _).symm))
