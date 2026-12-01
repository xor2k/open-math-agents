import OMAStatements.S_mo_371902

open Matrix Finset

namespace OMA.S_mo_371902

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- adapted from `frobSq_eq_trace_mul_self` in proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H1.lean
omit [DecidableEq ι] in
private lemma sum_entries_sq_eq_trace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j by simpa only [star_trivial] using hA.apply i j, sq]

-- adapted from `trace_mul_self_eq_sum_sq_eigenvalues` in proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H1.lean
private lemma trace_sq_eq_sum_eigenvalues_sq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal hA.eigenvalues
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  calc
    (A * A).trace = ((U * D * star U) * (U * D * star U)).trace := by rw [hspec]
    _ = (U * (D * (star U * U) * D) * star U).trace := by simp only [mul_assoc]
    _ = (U * (D * D) * star U).trace := by rw [hU, mul_one]
    _ = (D * D).trace := by rw [trace_mul_cycle, hU, one_mul]
    _ = ∑ i, hA.eigenvalues i ^ 2 := by
      rw [diagonal_mul_diagonal, trace_diagonal]
      simp only [sq]

-- adapted from `trace_mul_eq_eigenvalue_bilinear` in proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H1.lean
private lemma trace_mul_eq_overlap {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ∑ i, ∑ j, hA.eigenvalues i *
      ((star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        (hB.eigenvectorUnitary : Matrix ι ι ℝ)) i j) ^ 2 * hB.eigenvalues j := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := hB.eigenvectorUnitary
  let D := diagonal hA.eigenvalues
  let E := diagonal hB.eigenvalues
  let W := star U * V
  have hspecA : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hspecB : B = V * E * star V := by
    simpa [V, E, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hAB : (A * B).trace = (D * W * E * star W).trace := by
    have hWstar : star W = star V * U := by simp [W]
    calc
      (A * B).trace = (U * (D * W * E * star V)).trace := by
        rw [hspecA, hspecB]
        simp only [W, mul_assoc]
      _ = (D * W * E * star V * U).trace := trace_mul_comm _ _
      _ = (D * W * E * star W).trace := by
        rw [hWstar]
        simp only [mul_assoc]
  rw [hAB]
  simp only [Matrix.trace, diag_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, star_apply, star_trivial]
  ring

-- adapted from `sqMatrix_mem_doublyStochastic` in proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H1.lean
private lemma sq_entries_mem_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ Matrix.unitaryGroup ι ℝ) :
    (Matrix.of fun i j => W i j ^ 2) ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have h := congrArg (fun M : Matrix ι ι ℝ => M i i) (Unitary.mul_star_self_of_mem hW)
    simpa only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply_eq, of_apply, sq] using h
  · have h := congrArg (fun M : Matrix ι ι ℝ => M j j) (Unitary.star_mul_self_of_mem hW)
    simpa only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply_eq, of_apply, sq] using h

-- adapted from `bilinear_doublyStochastic_le` in proofs/riemannZeta.distinct_prop_lt.R1.H1.R1.H1.lean
private lemma exists_perm_ge_bilinear {a b : ι → ℝ} {S : Matrix ι ι ℝ}
    (hS : S ∈ doublyStochastic ℝ ι) :
    ∃ σ : Equiv.Perm ι, (∑ i, ∑ j, a i * S i j * b j) ≤ ∑ i, a i * b (σ i) := by
  classical
  let score (σ : Equiv.Perm ι) := ∑ i, a i * b (σ i)
  obtain ⟨σ, -, hσ⟩ := exists_max_image univ score univ_nonempty
  refine ⟨σ, ?_⟩
  have hbilinear : (∑ i, ∑ j, a i * S i j * b j) = ∑ i, a i * (S *ᵥ b) i := by
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  rw [hbilinear]
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hS
  rw [← hw_eq]
  simp only [sum_mulVec, smul_mulVec, permMatrix_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_sum]
  rw [sum_comm]
  calc
    (∑ τ : Equiv.Perm ι, ∑ i, a i * (w τ * b (τ i))) = ∑ τ, w τ * score τ := by
      refine sum_congr rfl fun τ _ => ?_
      change _ = w τ * ∑ i, a i * b (τ i)
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ τ, w τ * score σ :=
      sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hσ τ hτ) (hw_nonneg τ)
    _ = score σ := by rw [← sum_mul, hw_sum, one_mul]

private lemma exists_matching_le_sum_entries_sq {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm ι, (∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2) ≤
      ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  let W := star (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
    (hB.eigenvectorUnitary : Matrix ι ι ℝ)
  have hW : W ∈ Matrix.unitaryGroup ι ℝ :=
    mul_mem (Unitary.star_mem hA.eigenvectorUnitary.2) hB.eigenvectorUnitary.2
  obtain ⟨σ, hσ⟩ :=
    exists_perm_ge_bilinear (a := hA.eigenvalues) (b := hB.eigenvalues)
      (sq_entries_mem_doublyStochastic hW)
  have htrace : (A * B).trace ≤ ∑ i, hA.eigenvalues i * hB.eigenvalues (σ i) := by
    rw [trace_mul_eq_overlap hA hB]
    exact hσ
  refine ⟨σ, ?_⟩
  change _ ≤ ∑ i, ∑ j, (A - B) i j ^ 2
  rw [sum_entries_sq_eq_trace (hA.sub hB)]
  simp only [sub_mul, mul_sub, trace_sub, trace_mul_comm B A]
  rw [trace_sq_eq_sum_eigenvalues_sq hA, trace_sq_eq_sum_eigenvalues_sq hB]
  calc
    (∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2) =
        ∑ i, (hA.eigenvalues i ^ 2 + hB.eigenvalues (σ i) ^ 2 -
          2 * (hA.eigenvalues i * hB.eigenvalues (σ i))) :=
      sum_congr rfl fun i _ => by ring
    _ = (∑ i, hA.eigenvalues i ^ 2) + (∑ i, hB.eigenvalues i ^ 2) -
        2 * ∑ i, hA.eigenvalues i * hB.eigenvalues (σ i) := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum,
        Equiv.sum_comp σ (fun j => hB.eigenvalues j ^ 2)]
    _ ≤ _ := by linarith only [htrace]

end

end OMA.S_mo_371902

open OMA.S_mo_371902

theorem OMA.solution : type_of% @OMA.S_mo_371902.main := by
  intro n block A hA
  dsimp only
  let B := blockApprox block A
  have hB : B.IsHermitian := by
    apply IsHermitian.ext
    intro i j
    by_cases hij : block i = block j
    · simpa only [B, blockApprox, of_apply, if_pos hij, if_pos hij.symm] using hA.apply i j
    · simp only [B, blockApprox, of_apply, if_neg hij, if_neg (Ne.symm hij), star_zero]
  obtain ⟨σ, hσ⟩ := exists_matching_le_sum_entries_sq hA hB
  refine ⟨hB, σ, hσ.trans_eq ?_⟩
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : block i = block j <;> simp [B, blockApprox, hij]
