import OMAStatements.S_mo_230608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230608.main := by
  intro V S T w a b c h hb hc
  calc (∑ i ∈ S, w i) * b = ∑ i ∈ S, ∑ j ∈ T, w i * a i j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.mul_sum, hb i hi]
    _ = ∑ i ∈ S, ∑ j ∈ T, w j * a j i :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h i hi j hj
    _ = ∑ j ∈ T, ∑ i ∈ S, w j * a j i := Finset.sum_comm
    _ = (∑ j ∈ T, w j) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.mul_sum, hc j hj]
