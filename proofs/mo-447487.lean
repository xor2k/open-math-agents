import OMAStatements.S_mo_447487
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hG
  constructor
  · funext v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, hG v]
    simp
  · intro μ x hx he
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
    change x w ≠ 0 at hw
    obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun u => |x u|)
      ⟨w, Finset.mem_univ w⟩
    have hv : 0 < |x v| := lt_of_lt_of_le (abs_pos.mpr hw) (hmax w (Finset.mem_univ w))
    have ev := congrFun he v
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at ev
    apply le_of_mul_le_mul_right _ hv
    calc
      |μ| * |x v| = |∑ u ∈ G.neighborFinset v, x u| := by rw [← abs_mul, ev]
      _ ≤ ∑ u ∈ G.neighborFinset v, |x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ G.neighborFinset v, |x v| :=
        Finset.sum_le_sum fun u _ => hmax u (Finset.mem_univ u)
      _ = (d : ℝ) * |x v| := by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hG v, nsmul_eq_mul]
