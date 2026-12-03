import OMAStatements.S_mo_415945
import Mathlib
open NumberField
theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.mk_embedding w]; generalize InfinitePlace.embedding w = φ
  rw [InfinitePlace.isReal_mk_iff]
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (ComplexEmbedding.conjugate φ) (by ext x; simp)
  have hc : ComplexEmbedding.IsConj φ σ.symm := by
    unfold ComplexEmbedding.IsConj; exact hσ.symm
  by_cases h1 : σ.symm = 1
  · rw [h1] at hc; exact hc
  · have := ComplexEmbedding.orderOf_isConj_two_of_ne_one hc h1
    have hd : orderOf σ.symm ∣ Nat.card (L ≃ₐ[ℚ] L) := orderOf_dvd_natCard _
    rw [this] at hd
    exact absurd (hodd.of_dvd_nat hd) (by decide)
