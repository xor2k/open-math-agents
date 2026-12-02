import OMAStatements.S_arxiv_2608_28484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  rw [Fintype.sum_sigma]
  dsimp only
  unfold Matrix.permanent
  refine Finset.sum_congr rfl fun σ _ => ?_
  symm
  exact Fintype.prod_sum (fun j e => w (σ j) j e)
