import OMAStatements.S_mo_478118
import Mathlib



namespace H478118
open Matrix OMA.S_mo_478118

instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  smul := permute
  one_smul A := by apply Subtype.ext; rfl
  mul_smul σ τ A := by apply Subtype.ext; rfl

theorem smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) : σ • A = permute σ A := rfl

theorem setoid_eq (n : ℕ) : rowSetoid n = MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  ext A B
  change (∃ σ, permute σ A = B) ↔ ∃ σ, σ • B = A
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨σ⁻¹, by apply Subtype.ext; ext i j; simp [smul_def, permute, Equiv.Perm.inv_def]⟩
  · rintro ⟨σ, rfl⟩; exact ⟨σ⁻¹, by apply Subtype.ext; ext i j; simp [smul_def, permute, Equiv.Perm.inv_def]⟩

instance (n : ℕ) : ContinuousConstSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) := by
  constructor; intro σ
  apply Continuous.subtype_mk
  exact (continuous_subtype_val).matrix_submatrix _ _

instance (n : ℕ) : LocallyCompactSpace (Mat n) :=
  show LocallyCompactSpace (Fin n → Fin n → ℝ) from inferInstance

instance (n : ℕ) : SecondCountableTopology (Mat n) :=
  show SecondCountableTopology (Fin n → Fin n → ℝ) from inferInstance

instance (n : ℕ) : LocallyCompactSpace (InvertibleMatrix n) :=
  IsOpen.locallyCompactSpace (s := {A : Mat n | A.det ≠ 0})
    (isOpen_ne_fun (continuous_id.matrix_det) continuous_const)

instance (n : ℕ) : SecondCountableTopology (InvertibleMatrix n) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance (n : ℕ) : IsCancelSMul (Equiv.Perm (Fin n)) (InvertibleMatrix n) where
  left_cancel' σ A B h := by
    have := congrArg (fun C => σ⁻¹ • C) h
    simpa only [inv_smul_smul] using this
  right_cancel' σ τ A h := by
    have key : σ.symm = τ.symm := by
      ext i
      by_contra hne
      have hrow : A.val (σ.symm i) = A.val (τ.symm i) := by
        funext j
        have := congrFun (congrArg (fun C : InvertibleMatrix n => C.val i) h) j
        simpa [smul_def, permute] using this
      exact A.property (Matrix.det_zero_of_row_eq (fun hh => hne (congrArg Fin.val hh)) hrow)
    simpa using congrArg Equiv.symm key


open scoped Matrix.Norms.Elementwise

theorem emb (n : ℕ) : Topology.IsOpenEmbedding (Subtype.val : InvertibleMatrix n → Mat n) :=
  (isOpen_ne_fun (continuous_id.matrix_det) continuous_const).isOpenEmbedding_subtypeVal

instance (n : ℕ) : Nonempty (InvertibleMatrix n) := ⟨⟨1, by simp⟩⟩

noncomputable def cE (n : ℕ) : OpenPartialHomeomorph (InvertibleMatrix n) (Mat n) :=
  (emb n).toOpenPartialHomeomorph _

theorem cE_symm_val {n : ℕ} (A : InvertibleMatrix n) : (cE n).symm A.val = A := by
  have := (cE n).left_inv (x := A) (by simp [cE])
  simpa [cE] using this

noncomputable def phi {n : ℕ} (σ : Equiv.Perm (Fin n)) : Mat n →ₗ[ℝ] Mat n where
  toFun M := M.submatrix σ.symm id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem phi_smooth {n : ℕ} (σ : Equiv.Perm (Fin n)) : ContDiff ℝ ⊤ (phi σ) :=
  (LinearMap.toContinuousLinearMap (phi σ)).contDiff

theorem trans_smooth (n : ℕ)
    (hf : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n))))
    (p1 p2 : InvertibleMatrix n) :
    ContDiffOn ℝ ⊤ (((hf.localInverseAt p1).trans (cE n)).symm.trans ((hf.localInverseAt p2).trans (cE n)))
      (((hf.localInverseAt p1).trans (cE n)).symm.trans ((hf.localInverseAt p2).trans (cE n))).source := by
  set π := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (InvertibleMatrix n))
  set L2 := hf.localInverseAt p2
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  have hx' := hx
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.coe_trans, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply] at hx'
  obtain ⟨⟨hxc, -⟩, hs2, -⟩ := hx'
  have hL1 : ⇑(hf.localInverseAt p1).symm = π := hf.localInverseAt_symm p1
  have hL2 : ⇑(hf.localInverseAt p2).symm = π := hf.localInverseAt_symm p2
  rw [hL1] at hs2
  set A := (cE n).symm x
  have hA : A.val = x := by
    exact (cE n).right_inv hxc
  set B := L2 (π A)
  have hB1 : π B = π A := hf.apply_localInverseAt_of_mem hs2
  have hB2 : B ∈ L2.target := L2.map_source hs2
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ • A = B := Quotient.exact hB1
  let V : Set (InvertibleMatrix n) := π ⁻¹' L2.source ∩ (fun A' => σ • A') ⁻¹' L2.target
  have hV : IsOpen V := (L2.open_source.preimage continuous_quotient_mk').inter
    (L2.open_target.preimage (continuous_const_smul σ))
  refine ⟨Subtype.val '' V, (emb n).isOpenMap V hV, ⟨A, ⟨hs2, by simpa [hσ] using hB2⟩, hA⟩, ?_⟩
  refine ((phi_smooth σ).contDiffOn).congr ?_
  rintro y ⟨-, A', ⟨h1, h2⟩, rfl⟩
  simp only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, cE_symm_val]
  rw [hL1]
  have hmem : L2 (π A') ∈ L2.target := L2.map_source h1
  have heq : L2 (π A') = σ • A' := by
    apply hf.injOn_localInverseAt_target hmem h2
    rw [hf.apply_localInverseAt_of_mem h1]
    exact (Quotient.sound ⟨σ, rfl⟩ : π (σ • A') = π A').symm
  rw [heq]
  rfl

end H478118

theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  rw [H478118.setoid_eq]
  refine ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap,
    inferInstance, ContinuousConstSMul.secondCountableTopology, by
      simp [Module.finrank_matrix], ?_⟩
  have hf := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Equiv.Perm (Fin n)) (E := OMA.S_mo_478118.InvertibleMatrix n)).isCoveringMap.isLocalHomeomorph
  letI : ChartedSpace (OMA.S_mo_478118.Mat n) (OMA.S_mo_478118.InvertibleMatrix n) :=
    (H478118.cE n).singletonChartedSpace (by simp [H478118.cE])
  refine ⟨hf.chartedSpaceOfRightInverse (Quotient.mk_surjective.hasRightInverse.choose_spec), ?_⟩
  rintro e ⟨q, rfl⟩ e' ⟨q', rfl⟩
  rw [OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq,
    OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
  exact H478118.trans_smooth n hf _ _

