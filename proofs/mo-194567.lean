import OMAStatements.S_mo_194567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ hSRG v
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hSRG.regular v
  · intro w
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have e : ↑((G.induce (G.neighborSet v)).neighborSet w) ≃ ↑(G.commonNeighbors v w.1) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact hSRG.of_adj v w.1 w.2
