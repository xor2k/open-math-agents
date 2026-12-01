import OMAStatements.S_mo_253831

open scoped Matrix BigOperators

private theorem leaf_kernel_iff {V : Type} [Fintype V] (G : SimpleGraph (Bool ⊕ V))
    [DecidableRel G.Adj] (hleaf : ∀ i, G.Adj (.inl false) i ↔ i = .inl true)
    (x : Bool ⊕ V → ℚ) : G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
  classical
  let A := G.adjMatrix ℚ
  have leafColumn (i : Bool ⊕ V) : A i (.inl false) = if i = .inl true then 1 else 0 := by
    simp [A, G.adj_comm i (.inl false), hleaf]
  have centerDiag : A (.inl true) (.inl true) = 0 := by simp [A]
  have leafRow : (A *ᵥ x) (.inl false) = x (.inl true) := by
    simp [Matrix.mulVec, dotProduct, A, hleaf]
  have centerRow : (A *ᵥ x) (.inl true) =
      x (.inl false) + ∑ j, A (.inl true) (.inr j) * x (.inr j) := by
    simp [Matrix.mulVec, dotProduct, leafColumn, centerDiag]
  have remainingRow (i : V) : (A *ᵥ x) (.inr i) =
      A (.inr i) (.inl true) * x (.inl true) + ∑ j, A (.inr i) (.inr j) * x (.inr j) := by
    simp [Matrix.mulVec, dotProduct, leafColumn]
  change A *ᵥ x = 0 ↔ _
  constructor
  · intro hx
    have hc : x (.inl true) = 0 := leafRow.symm.trans (congrFun hx (.inl false))
    have hf := centerRow.symm.trans (congrFun hx (.inl true))
    refine ⟨hc, eq_neg_of_add_eq_zero_left hf, fun i => ?_⟩
    simpa only [hc, mul_zero, zero_add, Pi.zero_apply] using
      (remainingRow i).symm.trans (congrFun hx (.inr i))
  · rintro ⟨hc, hf, hr⟩
    funext i
    rcases i with b | i
    · cases b
      · rw [leafRow, hc, Pi.zero_apply]
      · rw [centerRow, hf, neg_add_cancel, Pi.zero_apply]
    · rw [remainingRow, hc, mul_zero, zero_add, hr i, Pi.zero_apply]

theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  constructor
  · intro V _ G _ hleaf x
    exact leaf_kernel_iff G hleaf x
  · intro n
    let G := SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)
    change G.IsTree ∧ Module.finrank ℚ (G.adjMatrix ℚ).mulVecLin.ker = n
    refine ⟨SimpleGraph.isTree_starGraph _, ?_⟩
    have hleaf (i : Bool ⊕ Fin n) : G.Adj (.inl false) i ↔ i = .inl true := by
      rcases i with b | i
      · cases b <;> simp [G]
      · simp [G]
    have centerEntry (j : Fin n) : G.adjMatrix ℚ (.inl true) (.inr j) = 1 := by
      simp [G]
    have leafEntry (i j : Fin n) : G.adjMatrix ℚ (.inr i) (.inr j) = 0 := by
      simp [G]
    have memKernel (x : Bool ⊕ Fin n → ℚ) : x ∈ (G.adjMatrix ℚ).mulVecLin.ker ↔
        x (.inl true) = 0 ∧ x (.inl false) = -(∑ j, x (.inr j)) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, leaf_kernel_iff G hleaf x]
      simp only [centerEntry, leafEntry, one_mul, zero_mul]
      simp
    let e : (G.adjMatrix ℚ).mulVecLin.ker ≃ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun x j => x.val (.inr j)
        invFun := fun y =>
          ⟨Sum.elim (fun b => if b then 0 else -(∑ j, y j)) y, (memKernel _).2 ⟨rfl, rfl⟩⟩
        left_inv := by
          intro x
          obtain ⟨hc, hf⟩ := (memKernel x.val).1 x.property
          apply Subtype.ext
          funext i
          rcases i with b | i
          · cases b
            · exact hf.symm
            · exact hc.symm
          · rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq.trans (Module.finrank_fin_fun ℚ)
