import OMAStatements.S_mo_239976
open OMA.S_mo_239976
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  classical
  intro n p lo hi x hx
  have hxint (i : Fin n) : IsIntegral ℚ (x i) := by
    apply IsAlgebraic.isIntegral
    exact ⟨p i, (hx i).1.ne_zero, (hx i).2.2.2.1⟩
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have hK : FiniteDimensional ℚ K := by
    have ha : ∀ a ∈ Set.range x, IsIntegral ℚ a := by
      rintro a ⟨i, rfl⟩
      exact hxint i
    exact IntermediateField.finiteDimensional_adjoin ha
  let _ : FiniteDimensional ℚ K := hK
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  let θ : ℝ := (t : ℝ)
  have hθ : IsIntegral ℚ θ := (IsIntegral.of_finite ℚ t).map K.val
  let L := IntermediateField.adjoin ℚ ({θ} : Set ℝ)
  have hθK : K ≤ L := by
    have hh : IntermediateField.adjoin ℚ ({t} : Set K) ≤ L.comap K.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      have ea : a = t := Set.mem_singleton_iff.mp ha
      subst a
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton θ)
    rw [ht] at hh
    intro a ha
    exact hh (show (⟨a, ha⟩ : K) ∈ (⊤ : IntermediateField ℚ K) from trivial)
  let y (i : Fin n) : L := ⟨x i, by
    change x i ∈ IntermediateField.adjoin ℚ ({θ} : Set ℝ)
    exact hθK (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))⟩
  let B := IntermediateField.adjoin.powerBasis hθ
  let C : Matrix (Fin n) (Fin B.dim) ℚ := fun i j => B.basis.repr (y i) j
  refine ⟨θ, B.dim, C, hθ, (IntermediateField.adjoin.powerBasis_dim hθ).symm, ?_, ?_⟩
  · intro i
    have hv := congrArg L.val (B.basis.sum_repr (y i))
    simpa [C, B, y, PowerBasis.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen,
      Algebra.smul_def] using hv.symm
  · have hrank : C.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range C)) := by
      rw [← Matrix.rank_transpose C]
      exact Matrix.rank_eq_finrank_span_cols _
    have h1 : LinearIndependent ℚ (L.val.toLinearMap ∘ y) ↔ LinearIndependent ℚ y := by
      constructor
      · intro h
        exact h.of_comp L.val.toLinearMap
      · intro h
        exact h.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have h2 : LinearIndependent ℚ (B.basis.equivFun ∘ y) ↔ LinearIndependent ℚ y := by
      constructor
      · intro h
        exact h.of_comp B.basis.equivFun.toLinearMap
      · intro h
        exact h.map' B.basis.equivFun.toLinearMap
          (LinearMap.ker_eq_bot.mpr B.basis.equivFun.injective)
    rw [hrank]
    have h3 : LinearIndependent ℚ C ↔ Module.finrank ℚ (Submodule.span ℚ (Set.range C)) = n := by
      constructor
      · intro h
        simpa using finrank_span_eq_card h
      · intro h
        let f := Finsupp.linearCombination ℚ C
        have hspan : LinearMap.range f = Submodule.span ℚ (Set.range C) :=
          Finsupp.range_linearCombination _
        have hr : Module.finrank ℚ (LinearMap.range f) = n := hspan ▸ h
        have hd : Module.finrank ℚ (Fin n →₀ ℚ) = n := by simp
        have hk := f.finrank_range_add_finrank_ker
        rw [hr, hd] at hk
        have hk0 : Module.finrank ℚ (LinearMap.ker f) = 0 := by omega
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
    exact h1.trans (h2.symm.trans h3)
