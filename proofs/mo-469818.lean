import OMAStatements.S_mo_469818

open Matrix

private lemma det_unitary_conjugate {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ) :
    (U.conjTranspose * P * U).det = P.det := by
  have hunit : U * U.conjTranspose = 1 := mem_unitaryGroup_iff.mp hU
  rw [det_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

-- Determinant sign obstruction adapted from `mo199635_det` in proofs/mo-199635.lean.
private lemma det_eq_zero_of_det_eq_det_neg {n : ℕ} (hn : Odd n)
    {P : Matrix (Fin n) (Fin n) ℂ} (h : P.det = (-P).det) : P.det = 0 := by
  rw [det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  constructor
  · intro n hn P hP U₁ hU₁ U₂ hU₂ h
    have hneg : U₁.conjTranspose * P * U₁ = U₂.conjTranspose * (-P) * U₂ := by
      simpa only [Matrix.mul_neg, Matrix.neg_mul] using eq_neg_of_add_eq_zero_left h
    have hdet := congrArg Matrix.det hneg
    rw [det_unitary_conjugate hU₁, det_unitary_conjugate hU₂] at hdet
    exact hP (det_eq_zero_of_det_eq_det_neg hn hdet)
  · intro U₁ hU₁ U₂ hU₂ h
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let XZ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    have hproduct : X * Z = XZ := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, Z, XZ, Matrix.mul_apply, Fin.sum_univ_two]
    let conj (U P : Matrix (Fin 2) (Fin 2) ℂ) := U.conjTranspose * P * U
    have hmul {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
        (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
        conj U (P * Q) = conj U P * conj U Q := by
      have hunit : U * U.conjTranspose = 1 := mem_unitaryGroup_iff.mp hU
      change U.conjTranspose * (P * Q) * U =
        (U.conjTranspose * P * U) * (U.conjTranspose * Q * U)
      calc
        _ = U.conjTranspose * P * (U * U.conjTranspose) * Q * U := by
          rw [hunit, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hneg (P : Matrix (Fin 2) (Fin 2) ℂ)
        (hP : P ∈ ({X, Z, XZ} : Set (Matrix (Fin 2) (Fin 2) ℂ))) :
        conj U₁ P = -conj U₂ P :=
      eq_neg_of_add_eq_zero_left (h P hP)
    have hX := hneg X (by simp)
    have hZ := hneg Z (by simp)
    have hXZ := hneg XZ (by simp)
    have hsame : conj U₁ XZ = conj U₂ XZ := by
      rw [← hproduct, hmul hU₁, hmul hU₂, hX, hZ, neg_mul_neg]
    have hzero : conj U₂ XZ = 0 := by
      ext i j
      exact CharZero.eq_neg_self_iff.mp
        (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) (hsame.symm.trans hXZ))
    have hdet : (conj U₂ XZ).det = XZ.det := det_unitary_conjugate hU₂ XZ
    have hdXZ : XZ.det = 1 := by norm_num [XZ, Matrix.det_fin_two]
    rw [hzero, det_zero, hdXZ] at hdet
    exact zero_ne_one hdet
