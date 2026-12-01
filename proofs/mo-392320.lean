import OMAStatements.S_mo_392320

open Polynomial

private theorem cubic_has_root {K : Type*} [Field K] {p : K[X]}
    (hdeg : p.natDegree = 3) (hp : ¬ Irreducible p) : ∃ x, p.IsRoot x := by
  by_contra h
  apply hp
  exact irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    (fun x hx => h ⟨x, hx⟩)

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgirr
  let _ : Fact (Irreducible g) := ⟨hgirr⟩
  have hmap : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree = 3 := by
    rw [natDegree_map, hf]
  have hmap_ne_one : (f.map (algebraMap ℚ (AdjoinRoot g))).natDegree ≠ 1 := by
    rw [hmap]
    decide
  constructor
  · intro h
    by_cases hfirr : Irreducible f
    · obtain ⟨x, hx⟩ := cubic_has_root hmap h
      let _ : Fact (Irreducible f) := ⟨hfirr⟩
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) x
          (by simpa only [Algebra.toRingHom_ofId, IsRoot, eval_map] using hx)
      have hfin_f : Module.finrank ℚ (AdjoinRoot f) = 3 :=
        finrank_quotient_span_eq_natDegree.trans hf
      have hfin_g : Module.finrank ℚ (AdjoinRoot g) = 3 :=
        finrank_quotient_span_eq_natDegree.trans hg
      let _ : FiniteDimensional ℚ (AdjoinRoot f) :=
        Module.finite_of_finrank_pos (by rw [hfin_f]; decide)
      let _ : FiniteDimensional ℚ (AdjoinRoot g) :=
        Module.finite_of_finrank_pos (by rw [hfin_g]; decide)
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := φ.toLinearMap) (hfin_f.trans hfin_g.symm)).mp φ.injective
      exact Or.inr ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩⟩
    · exact Or.inl hfirr
  · rintro (h | he) hirr
    · obtain ⟨x, hx⟩ := cubic_has_root hf h
      let i := algebraMap ℚ (AdjoinRoot g)
      apply hirr.not_isRoot_of_natDegree_ne_one hmap_ne_one (x := i x)
      change (f.map i).eval (i x) = 0
      calc
        (f.map i).eval (i x) = i (f.eval x) := eval_map_apply i x
        _ = 0 := by rw [show f.eval x = 0 from hx, map_zero]
    · obtain ⟨e⟩ := he
      apply hirr.not_isRoot_of_natDegree_ne_one hmap_ne_one (x := e.toAlgHom (AdjoinRoot.root f))
      simpa only [IsRoot, eval_map, ← aeval_def] using AdjoinRoot.aeval_algHom_eq_zero f e.toAlgHom
