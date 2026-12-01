import OMAStatements.S_arxiv_2608_15860
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite

open OMA.S_arxiv_2608_15860
open scoped BigOperators

namespace OMA.P_arxiv_2608_15860

private def unit (i j : Split) : ℤ := if j = i then 1 else 0

private theorem mem_of_edge {v : Split → ℤ} (a b c d : Vertex)
    (hd : [a, b, c, d].Nodup) (hv : v = edgeChange a b c d) :
    v ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, hd, hv⟩

-- These three changes are supported on the pairs {0, 1}, {0, 5}, and {1, 5}.
private theorem double_unit_mem : unit 0 + unit 0 ∈ realizable := by
  have h : unit 0 + unit 0 =
      edgeChange 0 1 4 5 + edgeChange 0 2 3 5 - edgeChange 1 3 2 4 := by decide
  rw [h]
  exact realizable.sub_mem
    (realizable.add_mem (mem_of_edge 0 1 4 5 (by decide) rfl)
      (mem_of_edge 0 2 3 5 (by decide) rfl))
    (mem_of_edge 1 3 2 4 (by decide) rfl)

private theorem unit_diff_mem (i : Split) : unit i - unit 0 ∈ realizable := by
  have from_sum {j : Split} (a b c d : Vertex) (hd : [a, b, c, d].Nodup)
      (hv : unit j + unit 0 = edgeChange a b c d) : unit j - unit 0 ∈ realizable := by
    simpa only [add_sub_add_right_eq_sub] using
      realizable.sub_mem (mem_of_edge a b c d hd hv) double_unit_mem
  fin_cases i
  · change unit 0 - unit 0 ∈ realizable
    rw [sub_self]
    exact realizable.zero_mem
  · exact from_sum 0 1 4 5 (by decide) (by decide)
  · exact mem_of_edge 0 1 3 5 (by decide) (by decide)
  · exact from_sum 0 1 3 4 (by decide) (by decide)
  · exact mem_of_edge 0 2 4 5 (by decide) (by decide)
  · exact from_sum 0 2 3 5 (by decide) (by decide)
  · exact mem_of_edge 0 2 3 4 (by decide) (by decide)
  · exact from_sum 1 2 3 4 (by decide) (by decide)
  · exact mem_of_edge 1 2 3 5 (by decide) (by decide)
  · exact from_sum 1 2 4 5 (by decide) (by decide)

end OMA.P_arxiv_2608_15860

open OMA.P_arxiv_2608_15860

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  have h : f = (∑ i : Split, f i • (unit i - unit 0)) + k • (unit 0 + unit 0) := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Int.zsmul_eq_mul,
      mul_sub, Finset.sum_sub_distrib]
    have hcoord : (∑ i : Split, f i * unit i j) = f j := by
      simp [unit]
    rw [hcoord, ← Finset.sum_mul, hk, add_mul, mul_add, sub_add_cancel]
  rw [h]
  exact realizable.add_mem
    (realizable.sum_mem fun i _ => realizable.zsmul_mem (unit_diff_mem i) (f i))
    (realizable.zsmul_mem double_unit_mem k)
