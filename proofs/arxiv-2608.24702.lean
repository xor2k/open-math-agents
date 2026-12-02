import OMAStatements.S_arxiv_2608_24702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f hf x
  congr 1
  unfold OMA.S_arxiv_2608_24702.hilbertSchmidtSq
  rw [← Finset.sum_product']
  symm
  refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ ?_
  rintro ⟨i, j⟩
  simp only [Fin.consEquiv_apply]
  rw [iteratedFDeriv_succ_apply_left]
  have : (Fin.tail fun a => (PiLp.single 2 ((Fin.cons i j : Fin (k+1) → Fin n) a) (1:ℝ) : EuclideanSpace ℝ (Fin n))) =
      fun a => PiLp.single 2 (j a) (1:ℝ) := by
    funext a
    simp [Fin.tail]
  simp [this]
