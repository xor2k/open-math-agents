import OMAStatements.S_mo_478118

/-!
As observed by mme on [MathOverflow](https://mathoverflow.net/questions/478118/quotient-of-gln-by-row-permutations),
a nonidentity row permutation can fix a matrix only if two rows coincide.
-/

namespace OMA.Mo478118

open Matrix OMA.S_mo_478118
open scoped Matrix.Norms.Elementwise

noncomputable section

local instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  smul := permute
  one_smul A := by apply Subtype.ext; rfl
  mul_smul σ τ A := by apply Subtype.ext; rfl

private theorem rowSetoid_eq_orbitRel (n : ℕ) :
    rowSetoid n = MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  ext A B
  change (∃ σ, permute σ A = B) ↔ ∃ σ, σ • B = A
  exact ⟨(rowSetoid n).iseqv.symm, (rowSetoid n).iseqv.symm⟩

local instance (n : ℕ) : ContinuousConstSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  constructor
  intro σ
  apply Continuous.subtype_mk
  exact (continuous_subtype_val).matrix_submatrix _ _

private theorem isOpen_invertible (n : ℕ) : IsOpen {A : Mat n | A.det ≠ 0} :=
  isOpen_ne_fun continuous_id.matrix_det continuous_const

local instance (n : ℕ) : LocallyCompactSpace (Mat n) :=
  show LocallyCompactSpace (Fin n → Fin n → ℝ) from inferInstance

local instance (n : ℕ) : SecondCountableTopology (Mat n) :=
  show SecondCountableTopology (Fin n → Fin n → ℝ) from inferInstance

local instance (n : ℕ) : LocallyCompactSpace (InvertibleMatrix n) :=
  (isOpen_invertible n).locallyCompactSpace

local instance (n : ℕ) : SecondCountableTopology (InvertibleMatrix n) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private theorem rows_injective {n : ℕ} (A : InvertibleMatrix n) : Function.Injective A.val := by
  intro i j h
  by_contra hij
  exact A.property (Matrix.det_zero_of_row_eq hij h)

local instance (n : ℕ) : IsCancelSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  left_cancel' σ A B h := by
    simpa only [inv_smul_smul] using congrArg (fun C => σ⁻¹ • C) h
  right_cancel' σ τ A h := by
    have hs : σ.symm = τ.symm :=
      Equiv.ext fun i => rows_injective A (congrArg (fun C : InvertibleMatrix n => C.val i) h)
    simpa only [Equiv.symm_symm] using congrArg Equiv.symm hs

private abbrev RowQuotient (n : ℕ) := Quotient (rowSetoid n)

private abbrev project {n : ℕ} : InvertibleMatrix n → RowQuotient n := Quotient.mk (rowSetoid n)

private theorem quotient_topology (n : ℕ) :
    IsCoveringMap (project (n := n)) ∧ T2Space (RowQuotient n) ∧
      SecondCountableTopology (RowQuotient n) := by
  change IsCoveringMap (Quotient.mk (rowSetoid n)) ∧ T2Space (Quotient (rowSetoid n)) ∧
    SecondCountableTopology (Quotient (rowSetoid n))
  rw [rowSetoid_eq_orbitRel]
  exact ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap,
    inferInstance, ContinuousConstSMul.secondCountableTopology⟩

private def matrixInclusion (n : ℕ) : OpenPartialHomeomorph (InvertibleMatrix n) (Mat n) := by
  letI : Nonempty (InvertibleMatrix n) := ⟨⟨1, by simp⟩⟩
  exact (isOpen_invertible n).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (fun A : InvertibleMatrix n => A.val)

/-- In the coordinates of a quotient chart, the inverse chart sends a matrix to its orbit. -/
private def IsProjectionChart {n : ℕ} (e : OpenPartialHomeomorph (RowQuotient n) (Mat n)) : Prop :=
  ∀ x ∈ e.target, ∃ A : InvertibleMatrix n, A.val = x ∧ project A = e.symm x

private theorem exists_projectionChart (n : ℕ) (q : RowQuotient n) :
    ∃ e : OpenPartialHomeomorph (RowQuotient n) (Mat n), q ∈ e.source ∧ IsProjectionChart e := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective q
  let h := (quotient_topology n).1.isLocalHomeomorph
  let lift := h.localInverseAt A
  let incl := matrixInclusion n
  refine ⟨lift.trans incl, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h.apply_self_mem_localInverseAt_source, Set.mem_univ _⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_target] at hx
    refine ⟨incl.symm x, incl.right_inv hx.1, ?_⟩
    exact (congrFun (h.localInverseAt_symm A) (incl.symm x)).symm

private abbrev quotientCharts (n : ℕ) : ChartedSpace (Mat n) (RowQuotient n) where
  atlas := {e | IsProjectionChart e}
  chartAt q := (exists_projectionChart n q).choose
  mem_chart_source q := (exists_projectionChart n q).choose_spec.1
  chart_mem_atlas q := (exists_projectionChart n q).choose_spec.2

private def rowPermutationLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    (Matrix.reindexLinearEquiv ℝ ℝ σ (Equiv.refl (Fin n))).toLinearMap

private theorem smooth_transition {n : ℕ}
    {e e' : OpenPartialHomeomorph (RowQuotient n) (Mat n)}
    (he : IsProjectionChart e) (he' : IsProjectionChart e') :
    ContDiffOn ℝ ⊤ (e.symm.trans e') (e.symm.trans e').source := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  obtain ⟨A, hAx, hA⟩ := he x hx.1
  obtain ⟨B, hBy, hB⟩ := he' (e' (e.symm x)) (e'.map_source hx.2)
  have hq : project A = project B := by rw [hA, hB, e'.left_inv hx.2]
  obtain ⟨σ, hσ⟩ : ∃ σ, permute σ A = B := Quotient.exact hq
  let P := rowPermutationLinear σ
  have permuted_value (M : InvertibleMatrix n) : (permute σ M).val = P M.val := rfl
  have hxP : P x = e' (e.symm x) := calc
    P x = P A.val := congrArg P hAx.symm
    _ = (permute σ A).val := (permuted_value A).symm
    _ = B.val := congrArg Subtype.val hσ
    _ = e' (e.symm x) := hBy
  -- The same permutation gives the transition wherever its image lies in the second chart.
  refine ⟨P ⁻¹' e'.target, e'.open_target.preimage P.continuous, ?_, ?_⟩
  · show P x ∈ e'.target
    rw [hxP]
    exact e'.map_source hx.2
  · apply P.contDiff.contDiffOn.congr
    intro z hz
    have hsource := hz.1
    rw [OpenPartialHomeomorph.trans_source] at hsource
    obtain ⟨C, hCz, hC⟩ := he z hsource.1
    obtain ⟨D, hDP, hD⟩ := he' (P z) hz.2
    have hCD : permute σ C = D := Subtype.ext (by rw [permuted_value, hCz, hDP])
    have hproj : project C = project D :=
      Quotient.sound (show (rowSetoid n).r C D from ⟨σ, hCD⟩)
    rw [hC, hD] at hproj
    change e' (e.symm z) = P z
    rw [hproj, e'.right_inv hz.2]

end

end OMA.Mo478118

open OMA.Mo478118 in
theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  obtain ⟨covering, hausdorff, secondCountable⟩ := quotient_topology n
  refine ⟨covering, hausdorff, secondCountable, by simp [Module.finrank_matrix], quotientCharts n, ?_⟩
  intro e he e' he'
  exact smooth_transition he he'
