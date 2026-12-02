import OMAStatements.S_mo_29586

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  have row (v : V) :
      (G.lapMatrix ℝ *ᵥ x) v = ∑ u ∈ G.neighborFinset v, (x v - x u) := by
    rw [G.lapMatrix_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  constructor
  · intro hx i j hij
    let component : Set V := {v | G.Reachable i v}
    obtain ⟨m, hm, hmax⟩ :=
      component.exists_max_image x component.toFinite ⟨i, SimpleGraph.Reachable.rfl⟩
    have him : G.Reachable i m := hm
    -- A component maximum propagates across each edge because its neighbor differences
    -- are nonnegative and sum to zero.
    have propagate (v : V) (hmv : G.Reachable m v) : x m = x v := by
      have walk := (SimpleGraph.reachable_iff_reflTransGen m v).mp hmv
      clear hmv
      induction walk with
      | refl => rfl
      | tail hwalk hadj ih =>
        rename_i u w
        have hiu := him.trans ((SimpleGraph.reachable_iff_reflTransGen m u).mpr hwalk)
        have hzero : (∑ z ∈ G.neighborFinset u, (x u - x z)) = 0 := by
          rw [← row, hx, Pi.zero_apply]
        have hnonneg (z : V) (hz : z ∈ G.neighborFinset u) : 0 ≤ x u - x z := by
          rw [← ih]
          exact sub_nonneg.mpr (hmax z (hiu.trans ((G.mem_neighborFinset _ _).mp hz).reachable))
        have hw := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero w
          ((G.mem_neighborFinset _ _).mpr hadj)
        exact ih.trans (sub_eq_zero.mp hw)
    exact (propagate i him.symm).symm.trans (propagate j (him.symm.trans hij))
  · intro hx
    funext v
    rw [row, Pi.zero_apply]
    exact Finset.sum_eq_zero fun u hu =>
      sub_eq_zero.mpr (hx v u ((G.mem_neighborFinset _ _).mp hu).reachable)
