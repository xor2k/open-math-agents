import OMAStatements.S_mo_443936

/-!
Source: https://mathoverflow.net/questions/443936
Credit: @Kay0k1

Finite pair groupoid after 1-truncation. Convolution on complex kernels is matrix multiplication and involution is conjugate transpose. Every kernel has a unique expansion in the arrow basis. No higher universal property or general completion is claimed.
-/

open OMA.S_mo_443936

theorem OMA.solution : type_of% @OMA.S_mo_443936.main := by
  intro I _ _ A B
  have coeff : ∀ (c : I → I → ℂ) (a b : I),
      (∑ i, ∑ j, Matrix.single i j (c i j)) a b = c a b := by
    intro c a b
    simp only [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  refine ⟨fun i j => Matrix.mul_apply, star_mul A B, ?_⟩
  refine ⟨fun i j => A i j, ?_, ?_⟩
  · ext a b
    exact (coeff _ a b).symm
  · intro c h
    funext a b
    exact (coeff c a b).symm.trans (congrArg (fun M : Matrix I I ℂ => M a b) h.symm)
