import OMAStatements.S_arxiv_2610_22550

open OMA.S_arxiv_2610_22550
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hcenter : (∑ i, w i * (x i - mean w x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
      one_mul, mean, sub_self]
  have hmean : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
    calc
      mean w (fun i => mean w x + t * (x i - mean w x)) =
          ∑ i, (w i * mean w x + t * (w i * (x i - mean w x))) := by
        unfold mean
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, w i) * mean w x + t * (∑ i, w i * (x i - mean w x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = mean w x := by rw [hw, hcenter, one_mul, mul_zero, add_zero]
  unfold variance
  rw [hmean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
