import OMAStatements.S_mo_116019

open Matrix OMA.S_mo_116019
open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_116019

private lemma mulVec_sum_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (∑ i, (M *ᵥ x) i ^ 2) ≤ ‖M‖ ^ 2 * ∑ j, x j ^ 2 := by
  have h := M.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  change ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
    (‖M‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ κ)‖) ^ 2 at hs
  simpa only [mul_pow, EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp] using hs

private lemma single_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    (∑ i, ((Pi.single j 1 : ι → ℝ) i) ^ 2) = 1 := by
  simp [Pi.single_apply, apply_ite (fun r : ℝ => r ^ 2)]

private lemma col_sum_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (j : κ) :
    (∑ i, M i j ^ 2) ≤ ‖M‖ ^ 2 := by
  have h := mulVec_sum_sq_le M (Pi.single j 1)
  rwa [mulVec_single_one, single_sum_sq, mul_one] at h

private lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hsum : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  have h : ‖M‖ ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    simp only [mul_pow, Real.sq_sqrt hsum, EuclideanSpace.real_norm_sq_eq, ofLp_toEuclideanCLM]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x.ofLp
  simpa only [Real.sq_sqrt hsum] using
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h

private lemma norm_ge_one_of_unit_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ha : IsUnit A.det) (j : ι) (hj : ∑ i, A i j ^ 2 = 1) :
    1 ≤ ‖A‖ ∧ 1 ≤ ‖A⁻¹‖ := by
  have hA := col_sum_sq_le A j
  rw [hj] at hA
  have hInv := mulVec_sum_sq_le A⁻¹ (A.col j)
  rw [← mulVec_single_one, mulVec_mulVec, nonsing_inv_mul A ha, one_mulVec] at hInv
  rw [single_sum_sq, mulVec_single_one, show (∑ i, (A.col j i) ^ 2) = 1 from hj, mul_one] at hInv
  exact ⟨(sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa using hA),
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa using hInv)⟩

-- adapted from `l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one` in proofs/mo-478333.lean
private lemma norm_le_one_of_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (hM : Mᵀ * M = 1) : ‖M‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix κ κ ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have hmul : ‖M‖ * ‖M‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, conjTranspose_eq_transpose_of_trivial, hM]
    exact h1
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa [pow_two] using hmul)

private lemma norm_block_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (T : Matrix ι ι ℝ) (c : ℝ) (hT : ‖T‖ ≤ c) (hc : 1 ≤ c) :
    ‖fromBlocks T 0 0 (1 : Matrix κ κ ℝ)‖ ≤ c := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  simp only [EuclideanSpace.real_norm_sq_eq, ofLp_toEuclideanCLM, mul_pow, Fintype.sum_sum_type,
    fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
  have hleft := mulVec_sum_sq_le T (x.ofLp ∘ Sum.inl)
  have hleft' : (∑ i, (T *ᵥ (x.ofLp ∘ Sum.inl)) i ^ 2) ≤ c ^ 2 * ∑ i, x.ofLp (Sum.inl i) ^ 2 :=
    hleft.trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hc0).2 hT) (by positivity))
  have hright : (∑ i, x.ofLp (Sum.inr i) ^ 2) ≤ c ^ 2 * ∑ i, x.ofLp (Sum.inr i) ^ 2 :=
    le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (c - 1)])
  rw [mul_add]
  exact add_le_add hleft' hright

-- The diagonal factor and its inverse are bounded by compressing A and its inverse.
private theorem square_bound (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ) (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (h : Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧ cond (fromCols Q A₁) ≤ cond (fromCols A₀ A₁) ^ 2 := by
  obtain ⟨hcol, hQ, -, hQR, hA⟩ := h
  set A := fromCols A₀ A₁
  set B := fromCols Q A₁
  let D : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks R 0 0 1
  let E : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ := fromRows 1 0
  have hfactor : B * D = A := by
    simp [A, B, D, fromCols_mul_fromBlocks, hQR]
  have hdetD : D.det = R.det := by simp [D]
  have hdet := hA
  change IsUnit A.det at hdet
  rw [← hfactor, det_mul, hdetD] at hdet
  have hB : IsUnit B.det := isUnit_of_mul_isUnit_left hdet
  have hR : IsUnit R.det := isUnit_of_mul_isUnit_right hdet
  have hE : Eᵀ * E = 1 := by
    simp [E, transpose_fromRows, fromCols_mul_fromRows]
  have hAE : A * E = Q * R := by
    simp [A, E, fromCols_mul_fromRows, hQR]
  have hR_eq : R = Qᵀ * (A * E) := by
    rw [hAE, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hE_eq : E = A⁻¹ * (Q * R) := by
    rw [← hAE, nonsing_inv_mul_cancel_left A E hA]
  have hRi_eq : R⁻¹ = Eᵀ * (A⁻¹ * Q) := by
    calc
      R⁻¹ = Eᵀ * (E * R⁻¹) := by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
      _ = Eᵀ * (A⁻¹ * Q) := by
        congr 1
        rw [hE_eq, ← Matrix.mul_assoc A⁻¹ Q R, Matrix.mul_assoc (A⁻¹ * Q),
          mul_nonsing_inv R hR, Matrix.mul_one]
  have hblockNorm (M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ)
      (U V : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
      ‖Uᵀ * (M * V)‖ ≤ ‖M‖ := by
    have hu := norm_le_one_of_transpose_mul_self U hU
    have hv := norm_le_one_of_transpose_mul_self V hV
    have hut : ‖Uᵀ‖ ≤ 1 := by
      rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    calc
      ‖Uᵀ * (M * V)‖ ≤ ‖Uᵀ‖ * ‖M * V‖ := l2_opNorm_mul _ _
      _ ≤ 1 * (‖M‖ * 1) := mul_le_mul hut
        ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = ‖M‖ := by simp
  have hRnorm : ‖R‖ ≤ ‖A‖ := by rw [hR_eq]; exact hblockNorm A Q E hQ hE
  have hRinorm : ‖R⁻¹‖ ≤ ‖A⁻¹‖ := by rw [hRi_eq]; exact hblockNorm A⁻¹ E Q hE hQ
  let j : Fin m := ⟨0, hm⟩
  obtain ⟨hAnorm, hAinorm⟩ := norm_ge_one_of_unit_col A hA (Sum.inl j) (hcol j)
  let D' : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks R⁻¹ 0 0 1
  have hDD' : D * D' = 1 := by
    simp [D, D', fromBlocks_multiply, mul_nonsing_inv R hR, fromBlocks_one]
  have hB_eq : B = A * D' := by rw [← hfactor, Matrix.mul_assoc, hDD', Matrix.mul_one]
  have hBi_eq : B⁻¹ = D * A⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, hfactor, mul_nonsing_inv A hA]
  have hBnorm : ‖B‖ ≤ ‖A‖ * ‖A⁻¹‖ := calc
    ‖B‖ = ‖A * D'‖ := congrArg norm hB_eq
    _ ≤ ‖A‖ * ‖D'‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul_of_nonneg_left
      (norm_block_le R⁻¹ ‖A⁻¹‖ hRinorm hAinorm) (norm_nonneg _)
  have hBinorm : ‖B⁻¹‖ ≤ ‖A‖ * ‖A⁻¹‖ := calc
    ‖B⁻¹‖ = ‖D * A⁻¹‖ := congrArg norm hBi_eq
    _ ≤ ‖D‖ * ‖A⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖A⁻¹‖ := mul_le_mul_of_nonneg_right
      (norm_block_le R ‖A‖ hRnorm hAnorm) (norm_nonneg _)
  refine ⟨hB, ?_⟩
  simpa only [OMA.S_mo_116019.cond, pow_two] using
    (mul_le_mul hBnorm hBinorm (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

-- Compare Frobenius upper bounds with lower bounds from the last columns.
private theorem increase_example :
    ∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
      (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Setup A₀ A₁ Q R ∧ cond (fromCols A₀ A₁) < cond (fromCols Q A₁) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 0, 4 / 5]
  let Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows 1 0
  let A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows R 0
  let A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := fromRows !![4; 2] !![1]
  let A := fromCols A₀ A₁
  let B := fromCols Q A₁
  let X : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    fromBlocks !![1, -(3 / 4); 0, 5 / 4] !![-(5 / 2); -(5 / 2)] 0 1
  let Y : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
    fromBlocks 1 !![-4; -2] 0 1
  have hAX : A * X = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, A₀, A₁, R, X, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one] <;> decide
  have hBY : B * Y = 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [B, Q, A₁, Y, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one] <;> decide
  refine ⟨A₀, A₁, Q, R, ⟨?_, ?_, ?_, ?_, isUnit_det_of_right_inverse hAX⟩, ?_⟩
  · intro j
    fin_cases j <;>
      norm_num [A₀, R, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  · simp [Q, transpose_fromRows, fromCols_mul_fromRows]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [R] at *
  · simp [A₀, Q]
  change cond A < cond B
  simp only [OMA.S_mo_116019.cond, inv_eq_right_inv hAX, inv_eq_right_inv hBY]
  have ha : ‖A‖ ^ 2 ≤ 23 := by
    convert norm_sq_le_sum_sq A using 1
    norm_num [A, A₀, A₁, R, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hx : ‖X‖ ^ 2 ≤ 133 / 8 := by
    convert norm_sq_le_sum_sq X using 1
    norm_num [X, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hb : 21 ≤ ‖B‖ ^ 2 := by
    convert col_sum_sq_le B (Sum.inr 0) using 1
    norm_num [B, A₁, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hy : 21 ≤ ‖Y‖ ^ 2 := by
    convert col_sum_sq_le Y (Sum.inr 0) using 1
    norm_num [Y, Matrix.one_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  apply (sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, mul_pow]
  calc
    ‖A‖ ^ 2 * ‖X‖ ^ 2 ≤ 23 * (133 / 8) :=
      mul_le_mul ha hx (sq_nonneg _) (by norm_num)
    _ < 21 * 21 := by norm_num
    _ ≤ ‖B‖ ^ 2 * ‖Y‖ ^ 2 := mul_le_mul hb hy (by norm_num) (sq_nonneg _)

end OMA.P_mo_116019

open OMA.P_mo_116019 in
theorem OMA.solution : type_of% @OMA.S_mo_116019.main := by
  constructor
  · exact increase_example
  · exact square_bound
