import OMAStatements.S_mo_129290

open scoped BigOperators
open OMA.S_mo_129290

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hG
  dsimp only
  intro x y
  simp only [neighborCounts, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  let d : ℤ := G.dist x y
  let r (z : V) : ℤ := G.dist x z
  -- The sum and difference of the centered moments isolate the two nonzero offsets.
  have summand (z : V) :
      let a := G.adjMatrix ℤ z y
      let first := r z * a - d * a
      let second := r z ^ 2 * a - 2 * d * (r z * a) + d ^ 2 * a
      2 * (if G.Adj y z ∧ r z = d + 1 then 1 else 0) = second + first ∧
      2 * (if G.Adj y z ∧ r z = d + (-1) then 1 else 0) = second - first := by
    dsimp only
    by_cases hyz : G.Adj y z
    · have hdist : r z = d + (-1) ∨ r z = d ∨ r z = d + 1 := by
        -- adapted from `tree_adj_dist_diff` in ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H4.R1.H4.lean
        have hupper := hG.dist_triangle (u := x) (v := y) (w := z)
        have hlower := hG.dist_triangle (u := x) (v := z) (w := y)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyz] at hupper
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyz.symm] at hlower
        dsimp [r, d]
        omega
      simp only [SimpleGraph.adjMatrix_apply, if_pos hyz.symm, mul_one, hyz, true_and]
      rcases hdist with hr | hr | hr <;> constructor <;> simp [hr] <;> ring
    · have hzy : ¬ G.Adj z y := fun h => hyz h.symm
      simp [SimpleGraph.adjMatrix_apply, hyz, hzy]
  exact ⟨Finset.sum_congr rfl (fun z _ => (summand z).1),
    Finset.sum_congr rfl (fun z _ => (summand z).2)⟩
