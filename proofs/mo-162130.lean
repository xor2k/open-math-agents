import OMAStatements.S_mo_162130
import Mathlib

namespace OMA.P_mo_162130

open InnerProductGeometry Matrix
open scoped MatrixOrder

lemma angle_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v u' v' : E) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h1 : inner ℝ u' v' = s * t * inner ℝ u v) (h2 : inner ℝ u' u' = s * s * inner ℝ u u)
    (h3 : inner ℝ v' v' = t * t * inner ℝ v v) : angle u' v' = angle u v := by
  have hu : ‖u'‖ = s * ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h2]
    ring
  have hv : ‖v'‖ = t * ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h3]
    ring
  unfold angle
  rw [h1, hu, hv]
  have e : s * ‖u‖ * (t * ‖v‖) = (s * t) * (‖u‖ * ‖v‖) := by ring
  rw [e, mul_div_mul_left _ _ (by positivity)]

lemma inner_sum_eq {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    inner ℝ (∑ k, O i k • a k) (∑ k, O j k • a k) = (O * gram ℝ a * Oᵀ) i j := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_apply, gram,
    of_apply, transpose_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma exists_X {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X * P * X = Q := by
  set R := CFC.sqrt P with hRdef
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg P
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hRps : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hR0
  have hRh : Rᴴ = R := hRps.isHermitian.eq
  have hdetR : IsUnit R.det := by
    have h := hP.det_pos
    rw [← hRR, det_mul] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0] at h; simp at h
  have h1 : R⁻¹ * R = 1 := nonsing_inv_mul R hdetR
  have h2 : R * R⁻¹ = 1 := mul_nonsing_inv R hdetR
  have hRih : (R⁻¹)ᴴ = R⁻¹ := by rw [conjTranspose_nonsing_inv, hRh]
  have hRinj : Function.Injective R.mulVec := by
    intro x y hxy
    have := congrArg (R⁻¹).mulVec hxy
    simpa [mulVec_mulVec, h1] using this
  have hRiinj : Function.Injective (R⁻¹).mulVec := by
    intro x y hxy
    have := congrArg R.mulVec hxy
    simpa [mulVec_mulVec, h2] using this
  set Mm := R * Q * R with hMm
  have hMpd : Mm.PosDef := by
    have := hQ.conjTranspose_mul_mul_same hRinj
    rwa [hRh] at this
  set T := CFC.sqrt Mm with hTdef
  have hT0 : 0 ≤ T := CFC.sqrt_nonneg Mm
  have hTT : T * T = Mm := CFC.sqrt_mul_sqrt_self Mm hMpd.posSemidef.nonneg
  have hTps : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hT0
  have hTpd : T.PosDef := by
    rw [hTps.posDef_iff_det_ne_zero]
    intro h0
    have h := hMpd.det_pos
    rw [← hTT, det_mul, h0] at h; simp at h
  refine ⟨R⁻¹ * T * R⁻¹, ?_, ?_⟩
  · have := hTpd.conjTranspose_mul_mul_same hRiinj
    rwa [hRih] at this
  · rw [← hRR]
    calc R⁻¹ * T * R⁻¹ * (R * R) * (R⁻¹ * T * R⁻¹)
        = R⁻¹ * T * (R⁻¹ * R) * (R * R⁻¹) * T * R⁻¹ := by simp only [mul_assoc]
      _ = R⁻¹ * (T * T) * R⁻¹ := by rw [h1, h2]; simp only [mul_one, mul_assoc]
      _ = (R⁻¹ * R) * Q * (R * R⁻¹) := by rw [hTT, hMm]; simp only [mul_assoc]
      _ = Q := by rw [h1, h2, one_mul, mul_one]

lemma star_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : star A = Aᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma diag_conj {n : ℕ} (d : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (diagonal d * G * diagonal d) i j = d i * d j * G i j := by
  simp [diagonal_mul, mul_diagonal]; ring

end OMA.P_mo_162130

open OMA.P_mo_162130 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_162130.main := by
  intro n a' b' ha hb
  obtain ⟨X, hX, hXPQ⟩ := exists_X (gram ℝ a') (gram ℝ b')
    (posDef_gram_of_linearIndependent ha) (posDef_gram_of_linearIndependent hb)
  have hXh := hX.isHermitian
  set U := hXh.eigenvectorUnitary with hU
  set d : Fin n → ℝ := hXh.eigenvalues with hd
  have hdpos : ∀ i, 0 < d i := fun i => hX.eigenvalues_pos i
  have hdiag : star (U : Matrix (Fin n) (Fin n) ℝ) * X * U = diagonal d := by
    have := hXh.conjStarAlgAut_star_eigenvectorUnitary
    simpa using this
  set O0 : Matrix (Fin n) (Fin n) ℝ := star (U : Matrix (Fin n) (Fin n) ℝ) with hO0
  have hO0T : O0ᵀ = U := by
    show (star (U : Matrix (Fin n) (Fin n) ℝ))ᵀ = U
    rw [star_real, transpose_transpose]
  have hO0O : O0 * O0ᵀ = 1 := by rw [hO0T, hO0]; exact Unitary.coe_star_mul_self U
  have hdet : O0.det * O0.det = 1 := by
    have := congrArg det hO0O
    rwa [det_mul, det_transpose, det_one] at this
  set s : Fin n → ℝ := fun i => if i.val = 0 then O0.det else 1 with hs
  have hss : ∀ i, s i * s i = 1 := by
    intro i; simp only [hs]; split_ifs
    · exact hdet
    · norm_num
  have hsd : diagonal s * diagonal s = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact hss i
  set O := diagonal s * O0 with hOdef
  have hOT : Oᵀ = O0ᵀ * diagonal s := by rw [hOdef, transpose_mul, diagonal_transpose]
  have hOO : O * Oᵀ = 1 := by
    rw [hOT, hOdef]
    calc diagonal s * O0 * (O0ᵀ * diagonal s) = diagonal s * (O0 * O0ᵀ) * diagonal s := by
          simp only [mul_assoc]
      _ = 1 := by rw [hO0O, mul_one, hsd]
  have hTO : Oᵀ * O = 1 := mul_eq_one_comm.mp hOO
  have hOdet : O.det = 1 := by
    rw [hOdef, det_mul, det_diagonal]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [det_isEmpty]
    · rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
      · simpa [hs] using hdet
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [hs, this]
      · simp
  have hOX : O * X * Oᵀ = diagonal d := by
    rw [hOT, hOdef]
    calc diagonal s * O0 * X * (O0ᵀ * diagonal s) = diagonal s * (O0 * X * O0ᵀ) * diagonal s := by
          simp only [mul_assoc]
      _ = diagonal s * diagonal d * diagonal s := by rw [hO0T, hdiag]
      _ = diagonal d := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; funext i
          have := hss i
          calc s i * d i * s i = (s i * s i) * d i := by ring
            _ = d i := by rw [this, one_mul]
  have hQ' : O * gram ℝ b' * Oᵀ = diagonal d * (O * gram ℝ a' * Oᵀ) * diagonal d := by
    rw [← hXPQ, ← hOX]
    calc O * (X * gram ℝ a' * X) * Oᵀ
        = O * X * (Oᵀ * O) * gram ℝ a' * (Oᵀ * O) * X * Oᵀ := by
          rw [hTO]; simp only [mul_one, mul_assoc]
      _ = O * X * Oᵀ * (O * gram ℝ a' * Oᵀ) * (O * X * Oᵀ) := by simp only [mul_assoc]
  refine ⟨O, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (n := Fin n) (R := ℝ)).mpr hOO, hOdet⟩, fun i j => ?_⟩
  · symm
    apply angle_scale _ _ _ _ (d i) (d j) (hdpos i) (hdpos j)
    · rw [inner_sum_eq, inner_sum_eq, hQ', diag_conj]
    · rw [inner_sum_eq, inner_sum_eq, hQ', diag_conj]
    · rw [inner_sum_eq, inner_sum_eq, hQ', diag_conj]
