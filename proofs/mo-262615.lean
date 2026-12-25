import OMAStatements.S_mo_262615
import Mathlib

open OMA.S_mo_262615

private lemma dot_star_self_eq {n : ℕ} (ξ : Fin n → ℂ) :
    dotProduct (star ξ) ξ = ((∑ k : Fin n, Complex.normSq (ξ k) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, Complex.mul_conj]

private lemma normSq_sum_pos {n : ℕ} (ξ : Fin n → ℂ) (hξ : ξ ≠ 0) :
    0 < ∑ k : Fin n, Complex.normSq (ξ k) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ξ k ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  have hle := Finset.single_le_sum (f := fun j : Fin n => Complex.normSq (ξ j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hk) hle

theorem OMA.solution : type_of% @OMA.S_mo_262615.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Real-valuedness of Wildberger moment map for skew-adjoint A
    intro n A ξ hskew hξ
    set w : ℂ := dotProduct (star ξ) (A.mulVec ξ)
    set S : ℝ := ∑ k : Fin n, Complex.normSq (ξ k)
    have hS_pos : 0 < S := normSq_sum_pos ξ hξ
    have hstar : star w = -w := by
      calc star w = dotProduct (star (A.mulVec ξ)) ξ := by
              dsimp only [w]
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
              exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = dotProduct (star ξ) (A.conjTranspose.mulVec ξ) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = dotProduct (star ξ) ((-A).mulVec ξ) := by rw [hskew]
        _ = -w := by rw [Matrix.neg_mulVec, dotProduct_neg]
    have hre0 : w.re = 0 := by
      have := congr_arg Complex.re hstar
      simp [Complex.conj_re] at this; linarith
    have heq : wildbergerPsi A ξ = ((w.im / S : ℝ) : ℂ) := by
      unfold wildbergerPsi
      rw [dot_star_self_eq]
      have hnum : -Complex.I * w = (w.im : ℂ) := by
        have hw : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
        calc -Complex.I * w = -Complex.I * ((w.im : ℂ) * Complex.I) := congr_arg (-Complex.I * ·) hw
          _ = (w.im : ℂ) * (-(Complex.I * Complex.I)) := by ring
          _ = (w.im : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one]
      rw [show dotProduct (star ξ) (A.mulVec ξ) = w from rfl, hnum]
      exact (Complex.ofReal_div w.im S).symm
    rw [heq]; exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩
  · -- (2) Projective invariance under c in C*
    intro n A ξ c hc
    unfold wildbergerPsi
    have hstar_c : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hnum : -Complex.I * (star c * (c * dotProduct (star ξ) (A.mulVec ξ))) =
        (star c * c) * (-Complex.I * dotProduct (star ξ) (A.mulVec ξ)) := by ring
    have hden : star c * (c * dotProduct (star ξ) ξ) = (star c * c) * dotProduct (star ξ) ξ := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hstar_c]
  · -- (3) Coadjoint equivariance under unitary U
    intro n A U ξ hU
    unfold wildbergerPsi
    have h1 : dotProduct (star (U.mulVec ξ)) ((U * A * U.conjTranspose).mulVec (U.mulVec ξ)) =
        dotProduct (star ξ) (A.mulVec ξ) := by
      calc dotProduct (star (U.mulVec ξ)) ((U * A * U.conjTranspose).mulVec (U.mulVec ξ))
          = dotProduct (star ξ) (U.conjTranspose.mulVec ((U * A * U.conjTranspose).mulVec (U.mulVec ξ))) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = dotProduct (star ξ) ((U.conjTranspose * U * A * (U.conjTranspose * U)).mulVec ξ) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (star ξ) (A.mulVec ξ) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have h2 : dotProduct (star (U.mulVec ξ)) (U.mulVec ξ) = dotProduct (star ξ) ξ := by
      calc dotProduct (star (U.mulVec ξ)) (U.mulVec ξ)
          = dotProduct (star ξ) (U.conjTranspose.mulVec (U.mulVec ξ)) := by
              rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = dotProduct (star ξ) ((U.conjTranspose * U).mulVec ξ) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct (star ξ) ξ := by rw [hU, Matrix.one_mulVec]
    rw [h1, h2]
  · -- (4) Maximal-torus convex-hull theorem
    intro n lam ξ hξ
    dsimp only
    set A := Matrix.diagonal (fun k : Fin n => (lam k : ℂ) * Complex.I)
    set S := ∑ k : Fin n, Complex.normSq (ξ k)
    have hS_pos : 0 < S := normSq_sum_pos ξ hξ
    have hp_nn : ∀ k : Fin n, 0 ≤ Complex.normSq (ξ k) / S :=
      fun k => div_nonneg (Complex.normSq_nonneg _) hS_pos.le
    have hp_sum : ∑ k : Fin n, Complex.normSq (ξ k) / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hpsi_eq : (wildbergerPsi A ξ).re = ∑ k : Fin n, (Complex.normSq (ξ k) / S) * lam k := by
      unfold wildbergerPsi
      rw [dot_star_self_eq]
      have hnum : -Complex.I * dotProduct (star ξ) (A.mulVec ξ) =
          ((∑ k : Fin n, Complex.normSq (ξ k) * lam k : ℝ) : ℂ) := by
        simp only [dotProduct, A, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
          Finset.mul_sum, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ => by
          have : -Complex.I * ((starRingEnd ℂ) (ξ k) * ((lam k : ℂ) * Complex.I * ξ k)) =
              (ξ k * (starRingEnd ℂ) (ξ k)) * (lam k : ℂ) * (-(Complex.I * Complex.I)) := by ring
          rw [this, Complex.I_mul_I, neg_neg, mul_one, Complex.mul_conj]; push_cast; rfl
      rw [hnum, show ((∑ k : Fin n, Complex.normSq (ξ k) * lam k : ℝ) : ℂ) / (S : ℂ) =
          (((∑ k : Fin n, Complex.normSq (ξ k) * lam k) / S : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hvtx : ∀ k : Fin n, (wildbergerPsi A (Pi.single k 1)).re = lam k := fun k => by
      unfold wildbergerPsi
      rw [dot_star_self_eq]
      have hS1 : ∑ j : Fin n, Complex.normSq ((Pi.single k (1 : ℂ) : Fin n → ℂ) j) = 1 := by
        simp [Pi.single_apply]
      have hnum : -Complex.I * dotProduct (star (Pi.single k (1 : ℂ))) (A.mulVec (Pi.single k (1 : ℂ))) =
          (lam k : ℂ) := by
        simp only [dotProduct, A, Matrix.mulVec_diagonal, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, star_one, one_mul, mul_one]
          rw [show -Complex.I * ((lam k : ℂ) * Complex.I) = (lam k : ℂ) * (-(Complex.I * Complex.I)) by ring,
            Complex.I_mul_I, neg_neg, mul_one]
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hS1, hnum, Complex.ofReal_one, div_one, Complex.ofReal_re]
    refine ⟨hp_nn, hp_sum, hpsi_eq, hvtx, fun lo hi hb => ?_⟩
    rw [hpsi_eq]
    constructor
    · calc lo = (∑ k : Fin n, Complex.normSq (ξ k) / S) * lo := by rw [hp_sum, one_mul]
        _ = ∑ k : Fin n, (Complex.normSq (ξ k) / S) * lo := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin n, (Complex.normSq (ξ k) / S) * lam k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).1 (hp_nn k)
    · calc ∑ k : Fin n, (Complex.normSq (ξ k) / S) * lam k
          ≤ ∑ k : Fin n, (Complex.normSq (ξ k) / S) * hi :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).2 (hp_nn k)
        _ = (∑ k : Fin n, Complex.normSq (ξ k) / S) * hi := (Finset.sum_mul _ _ _).symm
        _ = hi := by rw [hp_sum, one_mul]
