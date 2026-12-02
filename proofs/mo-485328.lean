import OMAStatements.S_mo_485328

open OMA.S_mo_485328

/-- The relation for `G ∪ G = G` kills the generator of `G`. -/
private theorem gen_eq_zero {K V : Type} [NormedField K] (G : Graph V) : gen K G = 0 := by
  classical
  have hjoin : joinG G G = G := by
    simpa only [joinG] using Finset.union_self G
  have hrel :
      Finsupp.single (joinG G G) (1 : K) - Finsupp.single G 1 - Finsupp.single G 1 ∈
        relations K V :=
    Submodule.subset_span ⟨G, G, rfl⟩
  rw [hjoin, sub_self, zero_sub, (relations K V).neg_mem_iff] at hrel
  rw [gen, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hrel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  obtain ⟨N, _, hN⟩ := h ℝ Bool 1 one_ne_zero
  let G : Graph Bool := {(false, true)}
  have hweight : weight 1 G = 2 := by
    norm_num [G, weight, deg, Real.rpow_one, Finset.filter_singleton]
  have hzero := hN G
  rw [gen_eq_zero, map_zero, hweight] at hzero
  exact (by norm_num : (0 : ℝ) ≠ 2) hzero
