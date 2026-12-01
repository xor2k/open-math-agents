import OMAStatements.S_mo_251568
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_251568
open Matrix
open scoped BigOperators Matrix MatrixOrder

namespace OMA.Mo251568

private theorem quadratic_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = ∑ i, ∑ j, x i * M i j * y j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private theorem block_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ) :
    blockPSD n m X U V ↔ (fromBlocks U X Xᵀ V).PosSemidef := by
  have form (x : Fin n → ℝ) (y : Fin m → ℝ) :
      Sum.elim x y ⬝ᵥ (fromBlocks U X Xᵀ V *ᵥ Sum.elim x y) =
        (x ⬝ᵥ (U *ᵥ x)) + 2 * (x ⬝ᵥ (X *ᵥ y)) + (y ⬝ᵥ (V *ᵥ y)) := by
    rw [fromBlocks_mulVec]
    change Sum.elim x y ⬝ᵥ Sum.elim (U *ᵥ x + X *ᵥ y) (Xᵀ *ᵥ x + V *ᵥ y) = _
    rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec]
    ring
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  constructor
  · rintro ⟨hU, hV, h⟩
    refine ⟨?_, fun z ↦ ?_⟩
    · change (fromBlocks U X Xᵀ V)ᵀ = fromBlocks U X Xᵀ V
      ext (i | i) (j | j)
      · exact hU j i
      · rfl
      · rfl
      · exact hV j i
    · have hxy := h (z ∘ Sum.inl) (z ∘ Sum.inr)
      rw [← quadratic_eq U, ← quadratic_eq X, ← quadratic_eq V, ← form] at hxy
      simpa only [Sum.elim_comp_inl_inr, star_trivial] using hxy
  · rintro ⟨hS, h⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun x y ↦ ?_⟩
    · exact congr_fun (congr_fun hS.eq (Sum.inl j)) (Sum.inl i)
    · exact congr_fun (congr_fun hS.eq (Sum.inr j)) (Sum.inr i)
    · simpa only [star_trivial, form, quadratic_eq] using h (Sum.elim x y)

private theorem pairing_eq {n m : ℕ} (X B : Matrix (Fin n) (Fin m) ℝ) :
    (∑ i, ∑ j, X i j * B i j) = trace (X * Bᵀ) := by
  simp only [trace, diag, mul_apply, transpose_apply]

private theorem pairing_le_of_gram {n m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) ι ℝ) (E : Matrix (Fin m) ι ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hB : contraction n m B) :
    2 * trace ((A * Eᵀ) * Bᵀ) ≤ trace (A * Aᵀ) + trace (E * Eᵀ) := by
  -- Apply the squared-distance inequality to each column of A and BE.
  have htrace : trace ((A * Eᵀ) * Bᵀ) = trace (Aᵀ * (B * E)) := by
    rw [← trace_transpose ((A * Eᵀ) * Bᵀ), transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, ← Matrix.mul_assoc B,
      trace_mul_comm (B * E)]
  rw [htrace, trace_mul_comm A Aᵀ, trace_mul_comm E Eᵀ]
  change 2 * (∑ k, ∑ i, A i k * (B * E) i k) ≤
    (∑ k, ∑ i, A i k * A i k) + (∑ k, ∑ j, E j k * E j k)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hk := hB (fun j ↦ E j k)
  change (∑ i, (B * E) i k ^ 2) ≤ ∑ j, E j k ^ 2 at hk
  have hs : (∑ i, 2 * (A i k * (B * E) i k)) ≤
      ∑ i, (A i k * A i k + (B * E) i k ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (A i k - (B * E) i k)]
  rw [Finset.sum_add_distrib] at hs
  rw [← Finset.mul_sum] at hs
  simp only [← sq] at hs ⊢
  linarith

private theorem nuclear_of_block {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (hP : blockPSD n m X U V)
    (ht : (∑ i, U i i) + (∑ j, V j j) ≤ 2 * t) : nuclearLe n m X t := by
  have hM := (block_iff X U V).mp hP
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hC
  let A : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ := of fun i k ↦ C k (Sum.inl i)
  let E : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ := of fun j k ↦ C k (Sum.inr j)
  have hX : X = A * Eᵀ := by
    ext i j
    exact congr_fun (congr_fun hC (Sum.inl i)) (Sum.inr j)
  have hU : U = A * Aᵀ := by
    ext i j
    exact congr_fun (congr_fun hC (Sum.inl i)) (Sum.inl j)
  have hV : V = E * Eᵀ := by
    ext i j
    exact congr_fun (congr_fun hC (Sum.inr i)) (Sum.inr j)
  intro (B : Matrix (Fin n) (Fin m) ℝ) hB
  have h := pairing_le_of_gram A E B hB
  rw [← hX, ← hU, ← hV, ← pairing_eq] at h
  change 2 * (∑ i, ∑ j, X i j * B i j) ≤ (∑ i, U i i) + (∑ j, V j j) at h
  linarith

private theorem gram_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (y : κ → ℝ) :
    y ⬝ᵥ ((Mᵀ * M) *ᵥ y) = (M *ᵥ y) ⬝ᵥ (M *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

private theorem block_of_gram {n m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) ι ℝ) (E : Matrix (Fin m) ι ℝ) :
    blockPSD n m (A * Eᵀ) (A * Aᵀ) (E * Eᵀ) := by
  apply (block_iff _ _ _).mpr
  have hW := posSemidef_self_mul_conjTranspose (fromRows A E)
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    fromRows_mul_fromCols] at hW
  simpa only [transpose_mul, transpose_transpose] using hW

private theorem block_of_nuclear {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (ht : nuclearLe n m X t) :
    ∃ U V, blockPSD n m X U V ∧ (∑ i, U i i) + (∑ j, V j j) ≤ 2 * t := by
  classical
  -- Diagonalize the Gram matrix and normalize the nonzero columns of XQ.
  have hG := posSemidef_conjTranspose_mul_self X
  rw [conjTranspose_eq_transpose_of_trivial] at hG
  let Q : Matrix (Fin m) (Fin m) ℝ := hG.isHermitian.eigenvectorUnitary
  let eigenvalues := hG.isHermitian.eigenvalues
  let σ : Fin m → ℝ := fun i ↦ Real.sqrt (eigenvalues i)
  have hσ (i) : σ i ^ 2 = eigenvalues i := Real.sq_sqrt (hG.eigenvalues_nonneg i)
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Q, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have hdiag : Xᵀ * X = Q * diagonal eigenvalues * Qᵀ := by
    simpa only [eigenvalues, Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hG.isHermitian.spectral_theorem
  let C := X * Q
  have hC : Cᵀ * C = diagonal eigenvalues := by
    calc
      Cᵀ * C = Qᵀ * (Xᵀ * X) * Q := by simp only [C, transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * (Q * diagonal eigenvalues * Qᵀ) * Q := by rw [← hdiag]
      _ = diagonal eigenvalues := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQtQ, one_mul,
          Matrix.mul_assoc, hQtQ, mul_one]
  have hzero (i : Fin m) (hi : σ i = 0) : ∀ a, C a i = 0 := by
    have hc : (fun a ↦ C a i) ⬝ᵥ (fun a ↦ C a i) = 0 := by
      change (Cᵀ * C) i i = 0
      rw [hC, diagonal_apply_eq, ← hσ, hi, zero_pow (by decide : 2 ≠ 0)]
    exact fun a ↦ congr_fun (dotProduct_self_eq_zero.mp hc) a
  let P := C * diagonal (fun i ↦ (σ i)⁻¹)
  let d : Fin m → ℝ := fun i ↦ if σ i = 0 then 0 else 1
  have hP : Pᵀ * P = diagonal d := by
    calc
      Pᵀ * P = diagonal (fun i ↦ (σ i)⁻¹) * (Cᵀ * C) * diagonal (fun i ↦ (σ i)⁻¹) := by
        simp [P, transpose_mul, Matrix.mul_assoc]
      _ = diagonal d := by
        rw [hC, diagonal_mul_diagonal, diagonal_mul_diagonal]
        congr 1
        funext i
        change (σ i)⁻¹ * eigenvalues i * (σ i)⁻¹ = d i
        rw [← hσ]
        by_cases hi : σ i = 0
        · simp [d, hi]
        · simp [d, hi, pow_two]
  have hX : X = P * diagonal σ * Qᵀ := by
    have hPD : P * diagonal σ = C := by
      ext a i
      rw [mul_diagonal, show P a i = C a i * (σ i)⁻¹ from mul_diagonal _ _ _ _]
      by_cases hi : σ i = 0
      · simp [hi, hzero i hi a]
      · rw [mul_assoc, inv_mul_cancel₀ hi, mul_one]
    rw [hPD]
    dsimp only [C]
    rw [Matrix.mul_assoc, hQQt, Matrix.mul_one]
  have hdσ (i : Fin m) : d i * σ i = σ i := by
    by_cases hi : σ i = 0 <;> simp [d, hi]
  -- The partial isometry attains the sum of the singular values.
  let B := P * Qᵀ
  have hB : contraction n m B := by
    intro y
    simp only [pow_two]
    change (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ y ⬝ᵥ y
    let z := Qᵀ *ᵥ y
    have hz : z ⬝ᵥ z = y ⬝ᵥ y := by
      rw [← gram_form, transpose_transpose, hQQt, one_mulVec]
    rw [show B *ᵥ y = P *ᵥ z from (mulVec_mulVec _ _ _).symm, ← hz, ← gram_form, hP]
    simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : σ i = 0
    · simpa [d, hi] using (mul_self_nonneg (z i))
    · simp [d, hi]
  have hpair : trace (X * Bᵀ) = ∑ i, σ i := by
    calc
      trace (X * Bᵀ) = trace (P * diagonal σ * Pᵀ) := by
        have hBt : Bᵀ = Q * Pᵀ := by simp [B, transpose_mul]
        rw [hX, hBt, Matrix.mul_assoc (P * diagonal σ), ← Matrix.mul_assoc Qᵀ,
          hQtQ, Matrix.one_mul]
      _ = ∑ i, σ i := by
        rw [trace_mul_cycle, hP, diagonal_mul_diagonal, trace_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ hdσ i
  have hσt := ht B hB
  rw [pairing_eq, hpair] at hσt

  -- Split each singular value equally between the two Gram factors.
  let D := diagonal (fun i ↦ Real.sqrt (σ i))
  have hDt : Dᵀ = D := by simp [D]
  have hDsq : D * D = diagonal σ := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  let A := P * D
  let E := Q * D
  have hAE : A * Eᵀ = X := by
    dsimp only [A, E]
    rw [transpose_mul, hDt, ← Matrix.mul_assoc (P * D),
      Matrix.mul_assoc P, hDsq]
    exact hX.symm
  have hA : trace (A * Aᵀ) = ∑ i, σ i := by
    rw [trace_mul_comm]
    dsimp only [A]
    rw [transpose_mul, hDt, ← Matrix.mul_assoc, Matrix.mul_assoc D Pᵀ, hP]
    dsimp only [D]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    change Real.sqrt (σ i) * d i * Real.sqrt (σ i) = σ i
    rw [mul_comm (Real.sqrt (σ i)) (d i), mul_assoc,
      Real.mul_self_sqrt (Real.sqrt_nonneg _), hdσ]
  have hE : trace (E * Eᵀ) = ∑ i, σ i := by
    rw [trace_mul_comm]
    dsimp only [E]
    rw [transpose_mul, hDt, ← Matrix.mul_assoc, Matrix.mul_assoc D Qᵀ,
      hQtQ, mul_one, hDsq, trace_diagonal]
  refine ⟨A * Aᵀ, E * Eᵀ, hAE ▸ block_of_gram A E, ?_⟩
  change trace (A * Aᵀ) + trace (E * Eᵀ) ≤ 2 * t
  rw [hA, hE]
  linarith

end OMA.Mo251568

open OMA.Mo251568 in
theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  intro n m s t _
  constructor
  · rintro ⟨X, hX, ht⟩
    obtain ⟨U, V, hPSD, htrace⟩ := block_of_nuclear X t ht
    exact ⟨X, U, V, hX, hPSD, htrace⟩
  · rintro ⟨X, U, V, hX, hPSD, htrace⟩
    exact ⟨X, hX, nuclear_of_block X U V t hPSD htrace⟩
