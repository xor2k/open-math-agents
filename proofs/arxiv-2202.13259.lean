import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Kronecker Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k ⟨U, hU1, hU2⟩ ⟨U', hW1, hW2⟩
  refine ⟨fun i => (U i) ⊗ₖ (U' i), ?_, ?_⟩
  · intro i
    have h1 := Matrix.mem_unitaryGroup_iff'.mp (hU1 i)
    have h2 := Matrix.mem_unitaryGroup_iff'.mp (hW1 i)
    rw [Matrix.mem_unitaryGroup_iff']
    show (U i ⊗ₖ U' i)ᴴ * (U i ⊗ₖ U' i) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h1' : (U i)ᴴ * U i = 1 := h1
    have h2' : (U' i)ᴴ * U' i = 1 := h2
    rw [h1', h2', Matrix.one_kronecker_one]
  · intro i j hij ⟨a, a'⟩ ⟨b, b'⟩
    show ‖((U i ⊗ₖ U' i)ᴴ * (U j ⊗ₖ U' j)) (a, a') (b, b')‖ = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.kronecker_apply,
      norm_mul, hU2 i j hij a b, hW2 i j hij a' b', Fintype.card_prod]
    push_cast
    rw [Real.sqrt_mul (by positivity)]
    field_simp
