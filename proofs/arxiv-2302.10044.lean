import OMAStatements.S_arxiv_2302_10044
open OMA.S_arxiv_2302_10044
open scoped BigOperators MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  classical
  intro G _ _ x
  simp only [characterIdempotent, Finset.smul_sum, MonoidAlgebra.smul_single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  have h (χ : MulChar G ℂ) :
      x χ • ((Fintype.card G : ℂ)⁻¹ * χ g) =
        (Fintype.card G : ℂ)⁻¹ * (χ g * x χ) := by
    rw [smul_eq_mul]
    ring
  simp only [h]
  exact (map_sum (MonoidAlgebra.lsingle g⁻¹ : ℂ →ₗ[ℂ] ℂ[G]) _ _).symm
