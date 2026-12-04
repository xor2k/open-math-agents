import OMAStatements.S_mo_292758

open OMA.S_mo_292758
open Matrix

namespace OMA.S_mo_292758

lemma j_mul_j (K : Type) [Field K] : j K * j K = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [j, Matrix.mul_apply, Fin.sum_univ_two]

lemma j_apply_self (K : Type) [Field K] (a : Fin 2) : j K a a = 0 := by
  fin_cases a <;> rfl

lemma j_transpose (K : Type) [Field K] : (j K)ᵀ = -j K := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [j]

end OMA.S_mo_292758

theorem OMA.solution : type_of% @OMA.S_mo_292758.main := by
  intro K _ n A
  let e := compRingEquiv (Fin n) (Fin 2) K
  let D : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) := diagonal fun _ => j K
  let J := symplecticForm K n
  let B : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K) :=
    Aᵀ.map Matrix.transpose
  change J * J = -1 ∧ (∀ i, J i i = 0) ∧ Jᵀ = -J ∧
    (A * quaternionAdjoint A = 1 ↔ e A * J * (e A)ᵀ = J)
  have heD : e D = J := rfl
  have heB : e B = (e A)ᵀ := rfl
  have hDsq : D * D = -1 := by
    simp only [D, Matrix.diagonal_mul_diagonal, j_mul_j]
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst k
      simp
    · simp [h]
  have hJsq : J * J = -1 := by
    simpa only [map_mul, map_neg, map_one, heD] using congrArg e hDsq
  have hJdiag (i : Fin n × Fin 2) : J i i = 0 := by
    rcases i with ⟨i, a⟩
    change D i i a a = 0
    simpa [D] using j_apply_self K a
  have hJtranspose : Jᵀ = -J := by
    ext ⟨i, a⟩ ⟨k, b⟩
    change D k i b a = -(D i k a b)
    by_cases h : i = k
    · subst k
      simpa [D] using congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M a b)
        (j_transpose K)
    · simp [D, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hadj : quaternionAdjoint A = -(D * B * D) := by
    apply Matrix.ext
    intro i k
    simp [quaternionAdjoint, quaternionConj, D, B, Matrix.diagonal_mul,
      Matrix.mul_diagonal, neg_mul]
  have hflat : e (quaternionAdjoint A) = -(J * (e A)ᵀ * J) := by
    rw [hadj, map_neg, map_mul, map_mul, heD, heB]
  refine ⟨hJsq, hJdiag, hJtranspose, ?_⟩
  let P := e A * J * (e A)ᵀ
  have hprod : e (A * quaternionAdjoint A) = -(P * J) := by
    rw [map_mul, hflat, mul_neg]
    simp only [P, mul_assoc]
  have hunit : A * quaternionAdjoint A = 1 ↔ -(P * J) = 1 := by
    rw [← hprod, ← map_one e]
    exact e.injective.eq_iff.symm
  change (A * quaternionAdjoint A = 1) ↔ P = J
  rw [hunit]
  constructor
  · intro h
    have hPJ : P * J = -1 := by
      simpa only [neg_neg] using congrArg Neg.neg h
    have hP : -P = -J := by
      calc
        -P = (P * J) * J := by rw [mul_assoc, hJsq, mul_neg, mul_one]
        _ = -J := by rw [hPJ, neg_mul, one_mul]
    exact neg_injective hP
  · intro h
    rw [h, hJsq, neg_neg]
