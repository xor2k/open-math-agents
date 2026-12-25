import OMAStatements.S_mo_262202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262202.main := by
  constructor
  · intro K V _ _ _ _ F c
    classical
    let E := LinearMap.ker (F - c • LinearMap.id)
    let k := Module.finrank K E
    let m := Module.finrank K V
    have hle : k ≤ m := Submodule.finrank_le E
    let eE := Module.finBasis K E
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl E
    let eW := Module.finBasis K W
    let eSum : Module.Basis (Fin k ⊕ Fin (Module.finrank K W)) K V :=
      (eE.prod eW).map (Submodule.prodEquivOfIsCompl E W hW)
    have hF_E : ∀ i : Fin k, F (eSum (Sum.inl i)) = c • eSum (Sum.inl i) := by
      intro i
      have hv : (eE i : V) ∈ E := (eE i).2
      simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hv
      simpa [eSum] using hv
    let M := LinearMap.toMatrix eSum eSum F
    have hblock : M = Matrix.fromBlocks (c • (1 : Matrix (Fin k) (Fin k) K))
        (Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j))
        0
        (Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inr j)) := by
      ext (i | i) (j | j)
      · dsimp only [M]; rw [LinearMap.toMatrix_apply]
        rw [hF_E j, map_smul, Finsupp.smul_apply, eSum.repr_self]
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · simp [Matrix.fromBlocks_apply₁₂]
      · dsimp only [M]; rw [LinearMap.toMatrix_apply]
        rw [hF_E j, map_smul, Finsupp.smul_apply, eSum.repr_self]
        simp
      · simp [Matrix.fromBlocks_apply₂₂]
    have hcp : F.charpoly = (Polynomial.X - Polynomial.C c) ^ k *
        (Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inr j)).charpoly := by
      rw [← LinearMap.charpoly_toMatrix F eSum]
      change M.charpoly = _
      rw [hblock, Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      have hdiag : c • (1 : Matrix (Fin k) (Fin k) K) = Matrix.diagonal (fun _ : Fin k ↦ c) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hdiag, Matrix.charpoly_diagonal]
      simp [Finset.prod_const, Finset.card_fin]
    have hne : F.charpoly ≠ 0 := (LinearMap.charpoly_monic F).ne_zero
    rw [hcp] at hne ⊢
    have hpow_rm : ∀ m : ℕ, ((Polynomial.X - Polynomial.C c) ^ m).rootMultiplicity c = m := by
      intro m; induction m with
      | zero => simp [Polynomial.rootMultiplicity_eq_zero]
      | succ m ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero
          (pow_ne_zero m (Polynomial.X_sub_C_ne_zero c)) (Polynomial.X_sub_C_ne_zero c)),
          ih, Polynomial.rootMultiplicity_X_sub_C]; simp
    rw [Polynomial.rootMultiplicity_mul hne, hpow_rm]
    exact Nat.le_add_right _ _
  · intro K V _ _ _ _ n b μ F c hF
    classical
    have hmat : LinearMap.toMatrix b b F = Matrix.diagonal μ := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      rw [hF j, map_smul, Finsupp.smul_apply, b.repr_self]
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal_apply]
    have hcp : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) := by
      rw [← LinearMap.charpoly_toMatrix F b, hmat, Matrix.charpoly_diagonal]
    have hmult : F.charpoly.rootMultiplicity c = (Finset.univ.filter (fun i : Fin n ↦ μ i = c)).card := by
      rw [hcp]
      clear hcp hmat hF
      have haux : ∀ s : Finset (Fin n),
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i))).rootMultiplicity c =
            (s.filter (fun i ↦ μ i = c)).card := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [Polynomial.rootMultiplicity_eq_zero]
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.filter_cons]
          have hne1 : (Polynomial.X - Polynomial.C (μ a)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
          have hne2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
          rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2), ih]
          by_cases hμa : μ a = c
          · subst hμa
            rw [if_pos rfl, Polynomial.rootMultiplicity_X_sub_C, Finset.card_cons]
            simp [add_comm]
          · rw [if_neg hμa, Polynomial.rootMultiplicity_eq_zero]
            · simp
            · simp [Polynomial.IsRoot, sub_ne_zero.mpr (Ne.symm hμa)]
      exact haux Finset.univ
    let S := {i : Fin n // μ i = c}
    let e : LinearMap.ker (F - c • LinearMap.id) ≃ₗ[K] (S → K) :=
      { toFun := fun v i ↦ b.repr v.1 i.1
        invFun := fun f ↦ ⟨∑ i : S, f i • b i.1, by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, map_sum, map_smul, Finset.smul_sum, sub_eq_zero]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [hF i.1, i.2, sub_self, smul_zero]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext
          have hFv : F v = c • v := by
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at hv
            exact hv
          have hcoord : ∀ i : Fin n, μ i ≠ c → b.repr v i = 0 := by
            intro i hne
            have h1 := congrArg (fun w : V ↦ b.repr w i) hFv
            have h2 : b.repr (F v) i = μ i * b.repr v i := by
              conv_lhs => rw [← b.sum_repr v]
              rw [map_sum, map_sum, Finsupp.finsetSum_apply]
              simp_rw [map_smul, hF, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
              rw [Finset.sum_eq_single i]
              · simp [mul_comm]
              · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
            have : (μ i - c) * b.repr v i = 0 := by linear_combination h1
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
          change ∑ i : S, b.repr v i.1 • b i.1 = v
          conv_rhs => rw [← b.sum_repr v]
          symm
          calc ∑ i : Fin n, b.repr v i • b i
              = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ μ i = c), b.repr v i • b i := by
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro i _ hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rw [hcoord i hi, zero_smul]
            _ = ∑ i : S, b.repr v i.1 • b i.1 := by
                refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : S))
                  (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                  (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
                  (fun _ _ ↦ rfl)
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            b.repr_self, smul_eq_mul]
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro ⟨j, hj⟩ _ hne
            have : j ≠ i := fun h ↦ hne (Subtype.ext h)
            simp [Finsupp.single_eq_of_ne this.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        map_add' := fun _ _ ↦ by funext i; simp
        map_smul' := fun _ _ ↦ by funext i; simp }
    refine ⟨hcp, ?_⟩
    rw [hmult, e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]
