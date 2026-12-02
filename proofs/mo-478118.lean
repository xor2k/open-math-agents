import OMAStatements.S_mo_478118
import Mathlib

open OMA.S_mo_478118
open Matrix Set Topology
open scoped Matrix.Norms.Elementwise

namespace OMA.Mo478118

private theorem contDiff_rowPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContDiff ℝ ⊤ (fun A : Mat n => A.submatrix σ.symm id) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ⊤ (fun A : Mat n => A (σ.symm i) j)
  exact (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin n → ℝ) (σ.symm i))

private theorem continuous_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permute σ : InvertibleMatrix n → InvertibleMatrix n) :=
  ((contDiff_rowPerm σ).continuous.comp continuous_subtype_val).subtype_mk _

private theorem permute_eq_self {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : InvertibleMatrix n}
    (h : permute σ A = A) : σ = 1 := by
  have rows : Function.Injective A.val := by
    intro i j hij
    by_contra hne
    exact A.property (Matrix.det_zero_of_row_eq hne hij)
  apply Equiv.ext
  intro i
  have hi : σ.symm (σ i) = σ i := rows (congrArg (fun B : InvertibleMatrix n => B.val (σ i)) h)
  simpa using hi.symm

private theorem isOpen_invertible (n : ℕ) : IsOpen {A : Mat n | A.det ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det

private theorem smoothAtlas (n : ℕ)
    (hf : IsLocalHomeomorph (Quotient.mk (rowSetoid n))) :
    ∃ C : ChartedSpace (Mat n) (Quotient (rowSetoid n)),
      ∀ e ∈ C.atlas, ∀ e' ∈ C.atlas,
        ContDiffOn ℝ ⊤ (e.symm.trans e') (e.symm.trans e').source := by
  let X := InvertibleMatrix n
  let p := Quotient.mk (rowSetoid n)
  have : Nonempty X := ⟨⟨1, by simp⟩⟩
  have hJ : IsOpenEmbedding (Subtype.val : X → Mat n) :=
    (isOpen_invertible n).isOpenEmbedding_subtypeVal
  let j := hJ.toOpenPartialHomeomorph Subtype.val
  let chart (A : X) := (hf.localInverseAt A).trans j
  have chart_source (A : X) : (chart A).source = (hf.localInverseAt A).source := by
    simp [chart, j]
  have chart_inv (A : X) (x : Mat n) : (chart A).symm x = p (j.symm x) :=
    congrFun (hf.localInverseAt_symm A) (j.symm x)
  obtain ⟨rep, hrep⟩ := (Quotient.mk_surjective (s := rowSetoid n)).hasRightInverse
  refine ⟨{
    atlas := range chart
    chartAt := fun q => chart (rep q)
    mem_chart_source := fun q => by
      rw [chart_source]
      have h : p (rep q) ∈ (hf.localInverseAt (rep q)).source :=
        hf.apply_self_mem_localInverseAt_source
      simpa only [show p (rep q) = q from hrep q] using h
    chart_mem_atlas := fun q => mem_range_self (rep q)
  }, ?_⟩
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ x hx
  let e := (chart A).symm.trans (chart B)
  have overlap_mem (y : Mat n) (hy : y ∈ e.source) :
      y ∈ j.target ∧ p (j.symm y) ∈ (hf.localInverseAt B).source := by
    change y ∈ ((chart A).symm.trans (chart B)).source at hy
    rw [OpenPartialHomeomorph.trans_source, chart_source] at hy
    have h : y ∈ ((hf.localInverseAt A).trans j).target := hy.1
    rw [OpenPartialHomeomorph.trans_target] at h
    exact ⟨h.1, by simpa only [mem_preimage, chart_inv] using hy.2⟩
  obtain ⟨hxj, hxB⟩ := overlap_mem x hx
  obtain ⟨σ, hσ⟩ : ∃ σ, permute σ (j.symm x) = hf.localInverseAt B (p (j.symm x)) :=
    Quotient.exact (hf.apply_localInverseAt_of_mem hxB).symm
  -- On the overlap, the second lift agrees with the same permutation on an open neighborhood.
  let V := j.target ∩ j.symm ⁻¹' (permute σ ⁻¹' (hf.localInverseAt B).target)
  have hV : IsOpen V :=
    j.isOpen_inter_preimage_symm ((hf.localInverseAt B).open_target.preimage (continuous_permute σ))
  have hxV : x ∈ V := by
    refine ⟨hxj, ?_⟩
    change permute σ (j.symm x) ∈ (hf.localInverseAt B).target
    rw [hσ]
    exact (hf.localInverseAt B).map_source hxB
  apply ContDiffAt.contDiffWithinAt
  refine (contDiff_rowPerm σ).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hV.inter e.open_source).mem_nhds ⟨hxV, hx⟩] with y hy
  have hyB := (overlap_mem y hy.2).2
  have hyEq : hf.localInverseAt B (p (j.symm y)) = permute σ (j.symm y) := by
    apply hf.injOn_localInverseAt_target ((hf.localInverseAt B).map_source hyB) hy.1.2
    exact (hf.apply_localInverseAt_of_mem hyB).trans
      (Quotient.sound (s := rowSetoid n) ⟨σ, rfl⟩)
  change (chart B) ((chart A).symm y) = y.submatrix σ.symm id
  rw [chart_inv]
  calc
    (chart B) (p (j.symm y)) = j (permute σ (j.symm y)) := congrArg j hyEq
    _ = (j (j.symm y)).submatrix σ.symm id := rfl
    _ = y.submatrix σ.symm id := by rw [j.right_inv hy.1.1]

end OMA.Mo478118

open OMA.Mo478118

theorem OMA.solution : type_of% @OMA.S_mo_478118.main := by
  intro n
  let G := Equiv.Perm (Fin n)
  let X := InvertibleMatrix n
  let : MulAction G X := {
    smul := permute
    one_smul _ := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl
  }
  have : ContinuousConstSMul G X := ⟨continuous_permute⟩
  have : IsCancelSMul G X :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ h => permute_eq_self h
  have : LocallyCompactSpace (Mat n) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  have : LocallyCompactSpace X :=
    (isOpen_invertible n).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology X :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : X → Mat n)).secondCountableTopology
  have hrel : rowSetoid n = MulAction.orbitRel G X := by
    apply Setoid.ext
    intro A B
    change (∃ σ : G, permute σ A = B) ↔ (∃ σ : G, permute σ B = A)
    exact ⟨(rowSetoid n).symm, (rowSetoid n).symm⟩
  have hp : IsCoveringMap (Quotient.mk (rowSetoid n)) := by
    rw [hrel]
    exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap
  refine ⟨hp, ?_, ?_, ?_, smoothAtlas n hp.isLocalHomeomorph⟩
  · rw [hrel]
    infer_instance
  · rw [hrel]
    exact ContinuousConstSMul.secondCountableTopology (Γ := G)
  · simp [Mat, Module.finrank_matrix]
